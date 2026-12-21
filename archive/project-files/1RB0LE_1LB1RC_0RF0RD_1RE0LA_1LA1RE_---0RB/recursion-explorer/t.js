const m=require('/home/user/scratch/core.js'); const fs=require('fs');
const log={}; fs.readFileSync('/mnt/project-files/1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/ghunt/rounds-6448.txt','utf8').split('\n').forEach(l=>{if(l&&l[0]!='#'){const r=l.split(' ').map(Number);log[r[0]]=r;}});
let n=5n,bad=0,t0=Date.now(),out=[];
for(let k=1;k<=696;k++){const e=m.evaluate(n); const L=log[k];
  const bits=e.result.toString(2).length;
  if(e.outcome!=='ok'||e.calls!==L[2]||e.maxd!==L[3]||bits!==L[1]){bad++; if(bad<5)console.log('mismatch',k,e.calls,e.maxd,bits,L);}
  if(m.Gfast(n)!==e.result){bad++;console.log('fast mismatch',k)}
  n=e.result; if(k%100==0||k==696) out.push(k+' '+n.toString(16));}
console.log('bad',bad,'time',(Date.now()-t0)/1000);
fs.writeFileSync('/home/user/scratch/js_orbit.txt',out.join('\n'));
// random: halts/loops
let c={ok:0,halt:0,loop:0,limit:0}; for(let i=0;i<3000;i++){let s=String(1+Math.floor(Math.random()*9));for(let j=1;j<6;j++)s+=Math.floor(Math.random()*10);c[m.evaluate(BigInt(s)).outcome]++;} console.log(c);
