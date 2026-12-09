/* Tiny independent Mega Drive/Genesis emulator prototype.
 * No external emulator core or third-party runtime.
 * Implements a first-pass 68000 interpreter, basic VDP memory/registers,
 * Plane A tile rendering, controller reads and a frame scheduler.
 * This is an evolving emulator: Z80, YM2612/PSG audio, sprites, DMA,
 * interrupts and many 68000 instructions still need implementation.
 */
(() => {
  "use strict";
  const SCREEN_W=320, SCREEN_H=224, RAM_SIZE=0x10000, ROM_LIMIT=0x400000;
  const canvas=document.getElementById("screen"), ctx=canvas.getContext("2d",{alpha:false});
  const status=document.getElementById("status");
  const image=ctx.createImageData(SCREEN_W,SCREEN_H);
  const pixels=image.data;
  const romUrl=document.body.dataset.rom;
  const keys=new Set();
  const keyMap={ArrowUp:0,ArrowDown:1,ArrowLeft:2,ArrowRight:3,z:4,x:5,c:6,Enter:7,a:8,s:9,d:10};
  const pad=()=>({up:keys.has("ArrowUp"),down:keys.has("ArrowDown"),left:keys.has("ArrowLeft"),right:keys.has("ArrowRight"),a:keys.has("z"),b:keys.has("x"),c:keys.has("c"),start:keys.has("Enter"),x:keys.has("a"),y:keys.has("s"),z:keys.has("d")});
  addEventListener("keydown",e=>{if(keyMap[e.key]!==undefined){keys.add(e.key);e.preventDefault();}});
  addEventListener("keyup",e=>keys.delete(e.key));
  const u32=n=>n>>>0, s8=n=>(n<<24)>>24, s16=n=>(n<<16)>>16;
  class VDP {
    constructor(){this.vram=new Uint16Array(0x8000);this.cram=new Uint16Array(64);this.vsram=new Uint16Array(40);this.regs=new Uint8Array(24);this.addr=0;this.code=0;this.pending=null;this.status=0x3400;this.autoinc=2;}
    control(word){
      if((word&0xc000)===0x8000){const r=(word>>>8)&0x1f;if(r<this.regs.length){this.regs[r]=word&255;if(r===15)this.autoinc=word&255;}this.pending=null;return;}
      if(this.pending===null){this.pending=word;return;}
      const first=this.pending;this.pending=null;
      this.addr=((first&0x3fff)|((word&3)<<14))&0xffff;
      this.code=((first>>>14)&3)|((word>>>2)&0x3c);
      if((word&0xe000)===0x8000){const r=(word>>>8)&0x1f;if(r<this.regs.length){this.regs[r]=word&255;if(r===15)this.autoinc=word&255;}}
    }
    dataWrite(word){
      if(this.code===1)this.vram[(this.addr>>>1)&0x7fff]=word;
      else if(this.code===3)this.cram[(this.addr>>>1)&63]=word&0x0eee;
      else if(this.code===5)this.vsram[(this.addr>>>1)%40]=word;
      this.addr=(this.addr+this.autoinc)&0xffff;
    }
    dataRead(){let v=this.code===1?this.vram[(this.addr>>>1)&0x7fff]:this.code===3?this.cram[(this.addr>>>1)&63]:this.vsram[(this.addr>>>1)%40];this.addr=(this.addr+this.autoinc)&0xffff;return v||0;}
    color(n){const c=this.cram[n&63];const r=((c>>1)&7)*36,g=((c>>5)&7)*36,b=((c>>9)&7)*36;return [r,g,b];}
    tilePixel(entry,x,y){
      const tile=entry&0x7ff,hflip=!!(entry&0x800),vflip=!!(entry&0x1000),pal=(entry>>>13)&3;
      const px=hflip?7-(x&7):(x&7),py=vflip?7-(y&7):(y&7);
      const base=(tile*32+py*4)&0xffff;
      const word=this.vram[((base+(px>>>2)*2)>>>1)&0x7fff]||0;
      const ci=(word>>>((3-(px&3))*4))&15;
      return ci?{index:pal*16+ci,priority:!!(entry&0x8000)}:null;
    }
    render(){
      const baseA=((this.regs[2]&0x38)<<10)>>>1,baseB=((this.regs[4]&7)<<13)>>>1;
      const hCells=40;
      for(let y=0;y<SCREEN_H;y++)for(let x=0;x<SCREEN_W;x++){
        const tx=x>>>3,ty=y>>>3;
        const eb=this.vram[(baseB+ty*hCells+tx)&0x7fff]||0;
        const ea=this.vram[(baseA+ty*hCells+tx)&0x7fff]||0;
        const pb=this.tilePixel(eb,x,y),pa=this.tilePixel(ea,x,y);
        const chosen=pa||pb,c=chosen?this.color(chosen.index):this.color(0),p=(y*SCREEN_W+x)*4;
        pixels[p]=c[0];pixels[p+1]=c[1];pixels[p+2]=c[2];pixels[p+3]=255;
      }
      // Render the linked sprite table. Sprite limits and collision timing are
      // intentionally approximated at this stage; clipping and transparency work.
      const sat=((this.regs[5]&0x7e)<<9)>>>1;
      let link=0,visited=0;
      while(link&&visited<80 || visited===0){
        if(visited>=80)break;
        const at=(sat+link*4)&0x7fff;
        const yw=this.vram[at]||0,sizeLink=this.vram[(at+1)&0x7fff]||0;
        const attr=this.vram[(at+2)&0x7fff]||0,xw=this.vram[(at+3)&0x7fff]||0;
        const sy=(yw&0x1ff)-128,sx=(xw&0x1ff)-128;
        const h=((sizeLink>>>10)&3)+1,v=((sizeLink>>>8)&3)+1;
        const tile=attr&0x7ff,hf=!!(attr&0x0800),vf=!!(attr&0x1000),pal=(attr>>>13)&3;
        for(let yy=0;yy<v*8;yy++)for(let xx=0;xx<h*8;xx++){
          const dx=sx+xx,dy=sy+yy;if(dx<0||dx>=SCREEN_W||dy<0||dy>=SCREEN_H)continue;
          const tx=hf?(h*8-1-xx)>>>3:xx>>>3,ty=vf?(v*8-1-yy)>>>3:yy>>>3;
          const px=hf?7-(xx&7):(xx&7),py=vf?7-(yy&7):(yy&7);
          const tileNo=(tile+tx*v+ty)&0x7ff,base=(tileNo*32+py*4)&0xffff;
          const word=this.vram[((base+(px>>>2)*2)>>>1)&0x7fff]||0,ci=(word>>>((3-(px&3))*4))&15;
          if(!ci)continue;
          const col=this.color(pal*16+ci),p=(dy*SCREEN_W+dx)*4;
          pixels[p]=col[0];pixels[p+1]=col[1];pixels[p+2]=col[2];pixels[p+3]=255;
        }
        link=sizeLink&0x7f;visited++;
        if(link===0)break;
      }
      ctx.putImageData(image,0,0);
    }
  }
  class Genesis {
    constructor(bytes){
      this.rom=bytes;this.ram=new Uint8Array(RAM_SIZE);this.vdp=new VDP();
      this.d=new Uint32Array(8);this.a=new Uint32Array(8);this.usp=0;this.sr=0x2700;this.pc=0;this.stopped=false;this.instructions=0;this.frame=0;
      this.reset();
    }
    read8(addr){
      addr>>>=0;
      if(addr<this.rom.length)return this.rom[addr];
      if(addr>=0xff0000&&addr<=0xffffff)return this.ram[addr&0xffff];
      if((addr&0xfffff0)===0xa10000){const p=pad();if((addr&0xff)===3)return (p.up?1:0)|(p.down?2:0)|(p.left?4:0)|(p.right?8:0)|(p.b?0x10:0)|(p.c?0x20:0)|(p.a?0x40:0)|(p.start?0x80:0);return 0xff;}
      return 0;
    }
    read16(addr){if((addr&0xffffe0)===0xc00000){const port=addr&0x1f;if(port===0||port===2)return this.vdp.dataRead();if(port===4||port===6)return this.vdp.status;return 0;}return (this.read8(addr)<<8)|this.read8(addr+1);}
    read32(addr){return ((this.read16(addr)<<16)|this.read16(addr+2))>>>0;}
    write8(addr,val){addr>>>=0;val&=255;if(addr>=0xff0000&&addr<=0xffffff)this.ram[addr&0xffff]=val;}
    write16(addr,val){val&=0xffff;if((addr&0xffffe0)===0xc00000){const port=addr&0x1f;if(port===0||port===2)this.vdp.dataWrite(val);else if(port===4||port===6)this.vdp.control(val);return;}if(addr>=0xff0000&&addr<=0xffffff){this.write8(addr,val>>>8);this.write8(addr+1,val);}}
    write32(addr,val){this.write16(addr,val>>>16);this.write16(addr+2,val);}
    fetch16(){const v=this.read16(this.pc);this.pc=(this.pc+2)>>>0;return v;}
    fetch32(){const v=this.read32(this.pc);this.pc=(this.pc+4)>>>0;return v;}
    reset(){this.d.fill(0);this.a.fill(0);this.a[7]=this.read32(0);this.usp=this.a[7];this.pc=this.read32(4)&0xffffff;if(!this.pc||this.pc===0xffffffff)this.pc=0x200;this.sr=0x2700;this.stopped=false;this.instructions=0;this.frame=0;}
    mask(size){return size===1?255:size===2?65535:0xffffffff;}
    sign(size,v){return size===1?s8(v):size===2?s16(v):v|0;}
    eaRead(mode,reg,size){
      const mask=this.mask(size),step=size===1&&reg===7?2:size;
      if(mode===0)return this.d[reg]&mask;
      if(mode===1)return this.a[reg]&mask;
      if(mode===2)return this.readSized(this.a[reg],size);
      if(mode===3){const a=this.a[reg];const v=this.readSized(a,size);this.a[reg]=u32(a+step);return v;}
      if(mode===4){this.a[reg]=u32(this.a[reg]-step);return this.readSized(this.a[reg],size);}
      if(mode===5){const a=u32(this.a[reg]+s16(this.fetch16()));return this.readSized(a,size);}
      if(mode===7&&reg===0)return this.readSized(s16(this.fetch16())>>>0,size);
      if(mode===7&&reg===1)return this.readSized(this.fetch32(),size);
      if(mode===7&&reg===2){const a=u32(this.pc+s16(this.fetch16()));return this.readSized(a,size);}
      if(mode===7&&reg===4)return size===1?this.fetch16()&255:size===2?this.fetch16():this.fetch32();
      return 0;
    }
    readSized(a,s){return s===1?this.read8(a):s===2?this.read16(a):this.read32(a);}
    writeSized(a,s,v){if(s===1)this.write8(a,v);else if(s===2)this.write16(a,v);else this.write32(a,v);}
    eaWrite(mode,reg,size,val){
      const mask=this.mask(size);val&=mask;
      if(mode===0){this.d[reg]=u32((this.d[reg]&~mask)|val);return;}
      if(mode===1){this.a[reg]=size===2?u32(s16(val)):u32(val);return;}
      let a;
      if(mode===2)a=this.a[reg];
      else if(mode===3){a=this.a[reg];this.a[reg]=u32(a+(size===1&&reg===7?2:size));}
      else if(mode===4){this.a[reg]=u32(this.a[reg]-(size===1&&reg===7?2:size));a=this.a[reg];}
      else if(mode===5)a=u32(this.a[reg]+s16(this.fetch16()));
      else if(mode===7&&reg===0)a=s16(this.fetch16())>>>0;
      else if(mode===7&&reg===1)a=this.fetch32();
      else return;
      this.writeSized(a,size,val);
    }
    flags(v,size){const m=this.mask(size),n=this.sign(size,v);this.sr&=~0x0f; if((v&m)===0)this.sr|=4;if(n<0)this.sr|=8;}
    condition(c){const n=!!(this.sr&8),z=!!(this.sr&4),v=!!(this.sr&2),carry=!!(this.sr&1);return [1, z, !z, !carry,carry,!n,n,!v,v,! (n!==v),n!==v,!z&&n===v,z||n!==v,!(carry||z),carry||z,true][c]||false;}
    step(){
      if(this.stopped)return;
      const op=this.fetch16(),top=op>>>12;this.instructions++;
      if(op===0x4e71)return;
      if(op===0x4e75){this.pc=this.read32(this.a[7]);this.a[7]=u32(this.a[7]+4);return;}
      if(op===0x4e73){this.sr=this.read16(this.a[7]);this.pc=this.read32(this.a[7]+2);this.a[7]=u32(this.a[7]+6);return;}
      if(op===0x4e72){this.sr=this.fetch16();this.stopped=true;return;}
      if((op&0xf100)===0x7000){const r=(op>>>9)&7;this.d[r]=u32(s8(op&255));this.flags(this.d[r],4);return;}
      if((op&0xf000)===0x6000){const c=(op>>>8)&15;let disp=op&255;if(disp===0)disp=s16(this.fetch16());else disp=s8(disp);if(c===1||this.condition(c)){if(c===1){this.a[7]=u32(this.a[7]-4);this.write32(this.a[7],this.pc);}this.pc=u32(this.pc+disp);}return;}
      if((op&0xf1c0)===0x41c0){const r=(op>>>9)&7,mode=(op>>>3)&7,er=op&7;let address;if(mode===2)address=this.a[er];else if(mode===5)address=u32(this.a[er]+s16(this.fetch16()));else if(mode===7&&er===1)address=this.fetch32();else address=this.eaRead(mode,er,4);this.a[r]=u32(address);return;}
      if(top===1||top===2||top===3){
        const size=top===1?1:top===3?2:4,sm=(op>>>3)&7,sr=op&7,dm=(op>>>6)&7,dr=(op>>>9)&7;
        const value=this.eaRead(sm,sr,size);
        if(dm===1){this.a[dr]=size===2?u32(s16(value)):u32(value);return;}
        this.eaWrite(dm,dr,size,value);this.flags(value,size);return;
      }
      if((op&0xff00)===0x4200){const sizeCode=(op>>>6)&3,size=sizeCode===0?1:sizeCode===1?2:4;if(sizeCode!==3){const v=this.eaRead((op>>>3)&7,op&7,size);this.eaWrite((op>>>3)&7,op&7,size,0);this.flags(0,size);}return;}
      if((op&0xff00)===0x4a00){const sc=(op>>>6)&3,size=sc===0?1:sc===1?2:4;if(sc!==3){const v=this.eaRead((op>>>3)&7,op&7,size);this.flags(v,size);}return;}
      if((op&0xffc0)===0x4ec0||(op&0xffc0)===0x4e80){const mode=(op>>>3)&7,reg=op&7;let target;if(mode===7&&reg===1)target=this.fetch32();else if(mode===7&&reg===0)target=s16(this.fetch16())>>>0;else target=this.eaRead(mode,reg,4);if((op&0xffc0)===0x4e80){this.a[7]=u32(this.a[7]-4);this.write32(this.a[7],this.pc);}this.pc=target>>>0;return;}
      if(top===9||top===13){
        const opmode=(op>>>6)&7,mode=(op>>>3)&7,er=op&7,dreg=(op>>>9)&7,sub=top===9;
        if(opmode<=2){const size=opmode===0?1:opmode===1?2:4,src=this.eaRead(mode,er,size),dst=this.d[dreg]&this.mask(size),res=sub?dst-src:dst+src;this.d[dreg]=u32((this.d[dreg]&~this.mask(size))|(res&this.mask(size)));this.flags(res,size);if(sub?dst<src:res>this.mask(size))this.sr|=1;return;}
        if(opmode>=4&&opmode<=6){const size=opmode===4?1:opmode===5?2:4,src=this.d[dreg]&this.mask(size),dst=this.eaRead(mode,er,size),res=sub?dst-src:dst+src;this.eaWrite(mode,er,size,res);this.flags(res,size);if(sub?dst<src:res>this.mask(size))this.sr|=1;return;}
        if(opmode===3||opmode===7){const src=this.eaRead(mode,er,opmode===3?2:4);this.a[dreg]=u32(sub?this.a[dreg]-src:this.a[dreg]+src);return;}
      }
      if(top===5){
        const sc=(op>>>6)&3,mode=(op>>>3)&7,reg=op&7,cond=(op>>>8)&15;
        if(sc===3){
          if(mode===1){const disp=s16(this.fetch16());if(!this.condition(cond)){const n=(this.d[reg]-1)&0xffff;this.d[reg]=(this.d[reg]&0xffff0000)|n;if(n!==0xffff)this.pc=u32(this.pc+disp);}return;}
          this.eaWrite(mode,reg,1,this.condition(cond)?255:0);return;
        }
        const size=sc===0?1:sc===1?2:4,n=((op>>>9)&7)||8,sub=!!(op&0x100);
        if(mode===1){this.a[reg]=u32(sub?this.a[reg]-n:this.a[reg]+n);return;}
        const old=this.eaRead(mode,reg,size),res=sub?old-n:old+n;this.eaWrite(mode,reg,size,res);this.flags(res,size);
        if(sub?old<n:res>this.mask(size))this.sr|=1;return;
      }
      // Immediate arithmetic/logical operations (ORI, ANDI, SUBI, ADDI, EORI, CMPI).
      if((op&0xff00)===0x0000||(op&0xff00)===0x0200||(op&0xff00)===0x0400||(op&0xff00)===0x0600||(op&0xff00)===0x0a00||(op&0xff00)===0x0c00){
        const sc=(op>>>6)&3;if(sc!==3){const size=sc===0?1:sc===1?2:4,mode=(op>>>3)&7,reg=op&7;
          const imm=size===1?this.fetch16()&255:size===2?this.fetch16():this.fetch32();
          const old=this.eaRead(mode,reg,size);let result=old,kind=(op>>>9)&7;
          if((op&0xff00)===0x0000)result=old|imm;
          else if((op&0xff00)===0x0200)result=old&imm;
          else if((op&0xff00)===0x0400)result=old-imm;
          else if((op&0xff00)===0x0600)result=old+imm;
          else if((op&0xff00)===0x0a00)result=old^imm;
          else result=old-imm;
          this.flags(result,size);
          if((op&0xff00)===0x0400|| (op&0xff00)===0x0600){
            const m=this.mask(size),carry=(op&0xff00)===0x0400?old<imm:result>m;
            const ov=(op&0xff00)===0x0400?(((old^imm)&(old^result)&(m===255?128:m===65535?32768:0x80000000))!==0):(((~(old^imm)&(old^result))&(m===255?128:m===65535?32768:0x80000000))!==0);
            if(carry)this.sr|=1;if(ov)this.sr|=2;
          }
          if((op&0xff00)!==0x0c00)this.eaWrite(mode,reg,size,result);
        }return;
      }
      // Register-to-EA and EA-to-register OR/AND/EOR/CMP arithmetic families.
      if([8,11,12].includes(top)){
        const opmode=(op>>>6)&7,reg=(op>>>9)&7,mode=(op>>>3)&7,er=op&7;
        if(opmode<=2||opmode>=4&&opmode<=6){
          const size=opmode%4===0?1:opmode%4===1?2:4,mask=this.mask(size);
          if(top===11&&opmode<=2){const src=this.eaRead(mode,er,size),dst=this.d[reg]&mask,res=dst-src;this.flags(res,size);const sign=size===1?128:size===2?32768:0x80000000;if(dst<src)this.sr|=1;if((((dst^src)&(dst^res))&sign)!==0)this.sr|=2;return;}
          if(opmode<=2){const src=this.eaRead(mode,er,size),dst=this.d[reg]&mask;let v=top===8?dst|src:top===12?dst&src:dst^src;this.d[reg]=u32((this.d[reg]&~mask)|(v&mask));this.flags(v,size);}
          else {const src=this.d[reg]&mask,dst=this.eaRead(mode,er,size);let v=top===8?dst|src:top===12?dst&src:dst^src;this.eaWrite(mode,er,size,v);this.flags(v,size);}
        }return;
      }
      // ADDQ/SUBQ to data or address registers; address arithmetic leaves condition codes unchanged.
      if((op&0xf000)===0x5000&&((op>>>6)&3)!==3){
        const sc=(op>>>6)&3,size=sc===0?1:sc===1?2:4,reg=op&7,mode=(op>>>3)&7,n=((op>>>9)&7)||8,sub=!!(op&0x100);
        if(mode===1){this.a[reg]=u32(sub?this.a[reg]-n:this.a[reg]+n);return;}
        const old=this.eaRead(mode,reg,size),v=sub?old-n:old+n;this.eaWrite(mode,reg,size,v);this.flags(v,size);if(sub?old<n:v>this.mask(size))this.sr|=1;return;
      }
      // DBcc and Scc.
      if((op&0xf0f8)===0x50c8){const cond=(op>>>8)&15,reg=op&7,disp=s16(this.fetch16());if(!this.condition(cond)){const n=(this.d[reg]-1)&0xffff;this.d[reg]=(this.d[reg]&0xffff0000)|n;if(n!==0xffff)this.pc=u32(this.pc+disp);}return;}
      if((op&0xf0c0)===0x50c0){const mode=(op>>>3)&7,reg=op&7;this.eaWrite(mode,reg,1,this.condition((op>>>8)&15)?255:0);return;}
      // Register shifts/rotates (single-bit arithmetic/logical shifts).
      if((op&0xf000)===0xe000&&((op>>>6)&3)!==3){
        const sc=(op>>>6)&3,size=sc===0?1:sc===1?2:4,reg=op&7,left=!!(op&0x0100),kind=(op>>>3)&3,count=((op>>>9)&7)||8,mask=this.mask(size),sign=size===1?128:size===2?32768:0x80000000;
        let v=this.d[reg]&mask,carry=0;
        for(let i=0;i<count;i++){if(left){carry=(v&sign)?1:0;v=(v<<1)&mask;}else{carry=v&1;v=(kind===0?(v>>>1)|(v&sign):v>>>1)&mask;}}
        this.d[reg]=u32((this.d[reg]&~mask)|v);this.flags(v,size);if(carry)this.sr|=1;return;
      }
      // EXT, SWAP, CLR and TST common system/data instructions.
      if((op&0xfff8)===0x4840){const r=op&7,v=this.d[r];this.d[r]=u32((v<<16)|(v>>>16));this.flags(this.d[r],4);return;}
      if((op&0xfff8)===0x4880){const r=op&7;this.d[r]=u32(s16(this.d[r]&255));this.flags(this.d[r],4);return;}
      if((op&0xfff8)===0x48c0){const r=op&7;this.d[r]=u32((this.d[r]<<16)>>16);this.flags(this.d[r],4);return;}
      // MOVE USP transfers.
      if((op&0xfff0)===0x4e60){const r=op&7;if(op&8)this.a[r]=this.usp||0;else this.usp=this.a[r];return;}
      // Unsupported opcodes are skipped as a safe first-pass fallback.
    }
    runFrame(){let budget=127000,guard=0;while(budget>0&&!this.stopped&&guard++<60000){this.step();budget-=4;}this.vdp.render();this.frame++;}
  }
  async function boot(){
    try{
      status.textContent="Loading game ROM…";
      const response=await fetch(romUrl);if(!response.ok)throw new Error("ROM request failed ("+response.status+")");
      const bytes=new Uint8Array(await response.arrayBuffer());
      if(bytes.length<0x200)throw new Error("The game file is too small to be a Genesis ROM.");
      const machine=new Genesis(bytes);window.genesisMachine=machine;
      status.textContent="Custom Genesis engine running · "+(bytes.length/1024).toFixed(0)+" KB ROM · keyboard: arrows, Z/X/C, A/S/D, Enter";
      let last=0,acc=0;
      function loop(t){if(!last)last=t;acc+=Math.min(50,t-last);last=t;while(acc>=16.67){machine.runFrame();acc-=16.67;}requestAnimationFrame(loop);}
      requestAnimationFrame(loop);
      document.getElementById("reset").addEventListener("click",()=>{machine.reset();status.textContent="CPU reset · custom engine active";});
    }catch(error){status.textContent="Could not start custom engine: "+error.message;console.error(error);}
  }
  boot();
})();