// Checks wordrun_f03.js: the 27 orbit checkpoints stated in F03Pair.lean, and 400 macro states against both
// machines run cell by cell from the blank tape.  Run: node check.js
const W=require('./wordrun_f03.js');
const fs=require('fs');
const lean=fs.readFileSync(require('path').join(__dirname,'..','F03Pair.lean'),'utf8');
// parse checkpoints "theorem reach_sN : iterWordMacro stepMacro N s0 = some sN"
const defs={};
const re=/private def (s\d+) : Sys := mkSys \.(\w+) (\[[^\]]*\]) (\[[^\]]*\])/gs;
let m; while((m=re.exec(lean))){ const p=x=>[...x.matchAll(/\(\.(\w+), (\d+)\)/g)].map(a=>[a[1],+a[2]]); defs[m[1]]={m:m[2],L:p(m[3]),R:p(m[4])}; }
const rr=/iterWordMacro stepMacro (\d+) s0 = some (s\d+)/g; const cks=[];
while((m=rr.exec(lean))) cks.push([+m[1],m[2]]);
console.log('defs',Object.keys(defs).length,'checkpoints',cks.length);
let s=W.S0, n=0, ok=0, bad=0; cks.sort((a,b)=>a[0]-b[0]);
for(const [k,name] of cks){ while(n<k){ s=W.stepMacro(s); n++; } if(JSON.stringify(s)===JSON.stringify(defs[name])) ok++; else {bad++; if(bad<3) console.log('MISMATCH',k,JSON.stringify(s),JSON.stringify(defs[name]));} }
console.log('ok',ok,'bad',bad);
// check against raw TM for both machines: each macro state tape must occur in order
function parse(t){const T={};t.split('_').forEach((tr,i)=>{for(const b of[0,1]){const x=tr.slice(3*b,3*b+3);T[i*2+b]=x[2]==='-'?null:[+x[0],x[1]==='R'?1:-1,x.charCodeAt(2)-65];}});return T;}
const Q={BR:1,CL:2,ER:4,FR:5};
for(const mach of ['1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---','1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---']){
  const T=parse(mach); const tape=new Map(); let h=0,q=0,step=0;
  let st=W.S0, matched=0; const N=400;
  const key=()=>{ // canonical config: state, head-relative trimmed left/right
    let lo=h,hi=h; for(const [k,v] of tape) if(v){ if(k<lo)lo=k; if(k>hi)hi=k; }
    const left=[],right=[]; for(let i=h-1;i>=lo;i--) left.push(tape.get(i)||0); for(let i=h;i<=hi;i++) right.push(tape.get(i)||0);
    const tr=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a.join('');}; return q+'|'+tr(left)+'|'+tr(right); };
  const want=s=>{ let left=W.encL(s.L), right=W.encR(s.R); let qq=Q[s.m];
    if(s.m==='CL'){ // head is on last cell of L: left list first cell is under head
      right=[left[0]??0,...right]; left=left.slice(1); }
    const tr=a=>{a=a.slice();while(a.length&&a[a.length-1]===0)a.pop();return a.join('');};
    return qq+'|'+tr(left)+'|'+tr(right); };
  let target=want(st);
  while(matched<N && step<5e7){
    if(key()===target){ matched++; st=W.stepMacro(st); if(!st){console.log('none');break;} target=want(st); }
    const a=T[q*2+(tape.get(h)||0)]; if(!a){console.log('halt');break;}
    tape.set(h,a[0]); h+=a[1]; q=a[2]; step++;
  }
  console.log(mach,'matched',matched,'macro states in order by step',step);
}
