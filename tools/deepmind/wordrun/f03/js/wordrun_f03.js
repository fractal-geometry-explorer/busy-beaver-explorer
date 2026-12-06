// JavaScript port of DeepMind's stepMacro for 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB--- and _1RC--- (cryptids PR 61,
// https://github.com/google-deepmind/cryptids/pull/61; the two proof files define it with the same text).
// Used by the explainer pages of both machines; checked by check.js.
// Frames are [tok, d]; L tokens 'O1','O01'; R tokens 'W001','Z00','W01','D011','D0011'.
function pushRun(t,k,L){ if(L.length && L[0][0]===t) return [[t,L[0][1]+k+1],...L.slice(1)]; return [[t,k],...L]; }
const pushO1=(n,L)=>pushRun('O1',n,L), pushO01=(n,L)=>pushRun('O01',n,L), pushW001=(n,R)=>pushRun('W001',n,R);
const pushO01Cnt=(k,L)=>k===0?L:pushO01(k-1,L);
const peelO1=(d,r)=>d===0?r:[['O1',d-1],...r];
const peelO01=(d,r)=>d===0?r:[['O01',d-1],...r];
const pushZeroFromO1=L=>L.length===0?[]:pushO01(0,peelO1(L[0][1],L.slice(1)));
const peelW001=(d,r)=>d===0?r:[['W001',d-1],...r];
function prependZ00(q,R){ let out=R; for(let i=0;i<q;i++) out=[['Z00',0],...out]; return out; }
function bumpZeroR(R){
  const pre=[]; let i=0;
  while(i<R.length && R[i][0]==='Z00'){ pre.push(['Z00',0]); i++; }
  if(i===R.length) return pre;
  const [t,d]=R[i], rest=R.slice(i+1); let tail;
  if(t==='W01') tail=pushW001(0,rest);
  else if(t==='W001') tail=[['Z00',0],['W01',0],...peelW001(d,rest)];
  else if(t==='D011') tail=[['D0011',0],...rest];
  else tail=[['Z00',0],['D011',0],...rest]; // D0011
  return pre.concat(tail);
}
const pushZerosR=(c,R)=>prependZ00(Math.floor(c/2), c%2===1?bumpZeroR(R):R);
function peelZeroR(R){
  if(!R.length) return [0,[]];
  const [t,d]=R[0], rest=R.slice(1);
  if(t==='Z00') return [0,bumpZeroR(rest)];
  if(t==='W001') return [0,[['W01',0],...peelW001(d,rest)]];
  if(t==='D0011') return [0,[['D011',0],...rest]];
  if(t==='W01') return [1,rest];
  return [2,rest]; // D011
}
const mk=(m,L,R)=>({m,L,R});
function finishOnesB(Lb,tot,Rs){
  if(tot===0) return mk('BR',Lb,Rs);
  const Lc=pushO01Cnt(Math.floor(tot/2),Lb);
  return tot%2===0?mk('BR',Lc,Rs):mk('ER',pushO1(0,Lc),Rs);
}
function bounceTailB(tailL,r,extra,Rs){
  const tot=r+extra;
  if(!tailL.length) return finishOnesB([['O01',0],['O1',0]],tot-1,Rs);
  if(tailL[0][0]==='O01'){ const t2=peelO01(tailL[0][1],tailL.slice(1)); return finishOnesB(pushZeroFromO1(pushO1(2,t2)),tot-1,Rs); }
  return null;
}
function stepClO01(L,R){
  if(!L.length||L[0][0]!=='O01') return null;
  const t1=peelO01(L[0][1],L.slice(1));
  if(t1.length && t1[0][0]==='O1') return bounceTailB(t1.slice(1),t1[0][1]+2,0,R);
  return bounceTailB(t1,1,0,R);
}
function stepBrO01(L,R){
  if(!L.length||L[0][0]!=='O01') return null;
  const [extra,Rs]=peelZeroR(R), d=L[0][1], rest=L.slice(1);
  if(d===0 && rest.length && rest[0][0]==='O1') return bounceTailB(rest.slice(1),rest[0][1]+3,extra,Rs);
  return bounceTailB(peelO01(d,rest),2,extra,Rs);
}
function stepClChain(L,R){
  const s1=stepClO01(L,R); if(!s1) return null;
  if(s1.m==='BR' && s1.L.length && s1.L[0][0]==='O01' && peelZeroR(s1.R)[0]===0) return stepBrO01(s1.L,s1.R);
  return s1;
}
function step1(s){
  const {m,L,R}=s;
  if(m==='ER'){
    if(!R.length) return mk('BR',pushO1(1,L),[]);
    const [t,d]=R[0], rest=R.slice(1);
    if(t==='W001') return mk('ER',pushO1(3*d+2,L),rest);
    if(t==='Z00'){
      if(!(L.length && L[0][0]==='O1')) return null;
      const dL=L[0][1], xs=L.slice(1);
      if(!(xs.length && xs[0][0]==='O01')) return null;
      const [ex1,Rs1]=peelZeroR(rest);
      if(ex1===0) return stepClChain(xs,pushZerosR(dL+2,[['W01',0],...Rs1]));
      if(ex1===1) return mk('CL',xs,pushZerosR(dL+2,[['D011',0],...Rs1]));
      return null;
    }
    if(t==='D0011') return mk('BR',pushZeroFromO1(pushO1(2,L)),rest);
    if(t==='W01') return mk('FR',pushO01(0,L),rest);
    return null; // D011
  }
  if(m==='BR'){
    if(!L.length) return null;
    if(L[0][0]==='O1'){
      const d=L[0][1], xs=L.slice(1), [extra,Rs]=peelZeroR(R);
      if(extra===0) return mk('CL',xs,pushZerosR(d,[['W01',0],...Rs]));
      if(extra===1) return mk('CL',xs,pushZerosR(d,[['D011',0],...Rs]));
      return null;
    }
    return stepBrO01(L,R);
  }
  if(m==='CL'){ if(L.length && L[0][0]==='O01') return stepClChain(L,R); return null; }
  // FR
  if(L.length>=2 && L[0][0]==='O01' && L[0][1]===0 && L[1][0]==='O1'){
    const [ex1,Rs]=peelZeroR(R);
    if(ex1!==0) return null;
    const [ex2,Rs2]=peelZeroR(Rs);
    return finishOnesB(pushZeroFromO1(pushO1(2,L.slice(1))),ex2,Rs2);
  }
  return null;
}
const WL={O1:[1],O01:[0,1]}, WR={W001:[0,0,1],Z00:[0,0],W01:[0,1],D011:[0,1,1],D0011:[0,0,1,1]};
const SR={W001:1,Z00:0,W01:0,D011:0,D0011:0};
const topBitsL=L=>L.length?WL[L[0][0]].length*(L[0][1]+1):0;
const topBitsR=R=>R.length?WR[R[0][0]].length*(SR[R[0][0]]*R[0][1]+1):0;
function stepMacro(s){
  if(s.R.length>=8 && topBitsL(s.L)<=3 && topBitsR(s.R)<=3){
    let t=s; for(let i=0;i<6 && t;i++) t=step1(t);
    if(t) return t;
  }
  return step1(s);
}
// cells outward from the head
function encL(L){ const o=[]; for(const [t,d] of L) for(let i=0;i<=d;i++) o.push(...WL[t]); return o; }
function encR(R){ const o=[]; for(const [t,d] of R) for(let i=0;i<SR[t]*d+1;i++) o.push(...WR[t]); return o; }
const S0=mk('BR',[['O01',2],['O1',0]],[['W001',0]]);
if(typeof module!=='undefined') module.exports={stepMacro,step1,encL,encR,S0};
