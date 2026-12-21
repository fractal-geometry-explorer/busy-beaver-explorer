# Build the explainer section "particles" (interactive collision viewer) for one machine.
import sys,json,re
from tm import parse
from ptable import travel_sets, embed
from genpart import transit
def census(fn):
    C={}
    for l in open(fn):
        m=re.match(r'\s*(\d+) first\s+(\d+)\s+([LR]) ([A-F]) (\S+)',l)
        if m: C[(m.group(3),m.group(4),m.group(5))]=(int(m.group(1)),int(m.group(2)))
    return C
def rows(M,words,C):
    T=parse(M);TR,TL=travel_sets(T);out=[]
    for w in words:
        for dd in (1,-1):
            seen=set()
            for j in range(4):
                x0=(-24-j) if dd==1 else len(w)+23+j
                r0=embed(w,400)[x0]
                for s in range(6):
                    if (s,r0) not in (TR if dd==1 else TL): continue
                    try: res=transit(M,w,dd,s,x0,K=8,far=6)
                    except KeyError: res=None
                    if res is None: continue
                    a='ABCDEF'[res['s0']]
                    if a in seen: continue
                    seen.add(a)
                    # pre-roll from far away (its start leaves a seam), keep the tape when the head is 22 cells from the defect
                    X0=(-72-j) if dd==1 else len(w)+71+j
                    r1=embed(w,400)[X0]
                    if (s,r1) not in (TR if dd==1 else TL): continue
                    t=embed(w,400);p=X0;st=s;n=0
                    ok=True
                    while not ((dd==1 and p>=-22) or (dd==-1 and p<=len(w)+21)):
                        if p not in t or n>3000: ok=False;break
                        wv,d,ns=T[(st,t[p])];t[p]=wv;p+=d;st=ns;n+=1
                    if not ok: continue
                    pre=dict(t);ps=p;ss=st;m=0
                    while not ((dd==1 and p==-1) or (dd==-1 and p==len(w))):
                        wv,d,ns=T[(st,t[p])];t[p]=wv;p+=d;st=ns;m+=1
                    if 'ABCDEF'[st]!=a: continue
                    total=m+res['steps']+(0 if res['halt'] else 14)
                    lo=-36;hi=len(w)+36
                    tape=''.join(str(pre[i]) for i in range(lo,hi))
                    s_=ss;x0=ps
                    kind='halts' if res['halt'] else ('passes' if res['exit']==dd else 'turns back')
                    c=C.get(('R' if dd==1 else 'L',a,w),(0,0))
                    out.append(dict(w=w,d='R' if dd==1 else 'L',a=a,k=kind,tape=tape,p=x0-lo,s=s_,n=total,cnt=c[0],first=c[1],off=-lo,len=len(w)))
    return out
HTML='''<p>Between defects the head travels through the <code>10</code> background in a fixed rhythm. A defect is a spot where two equal cells touch: a doubled 0 or 1 (<code>00</code>, <code>11</code>), a block of three (<code>000</code>, <code>111</code>) or of four (<code>0000</code>, <code>1111</code>). Each pass of the head flips the cells it crosses, so one defect shows as a doubled 0 after one pass and as a doubled 1 after the next. When the travelling head reaches one, what happens depends only on the defect and on the <em>phase</em> of the head, which can be read off its state on the last background cell before the defect. Each row of the table below is one such collision, simulated exactly on an isolated defect, and each is a Lean theorem in <code>lean/Particles.lean</code> (kernel, <code>rfl</code>). The last column counts how often the real run, from blank tape, met that defect in that phase in its first 10<sup>10</sup> steps (C++ census <code>tools/defectgas/clhit.cpp</code>, trusted).</p>
__LEAD__
<div style="overflow-x:auto"><table class="tbl" id="pgTab"><thead><tr><th>defect</th><th>head moving</th><th>arrives in</th><th>outcome</th><th>met in 10<sup>10</sup> steps</th></tr></thead><tbody></tbody></table></div>
<p class="cap">Click a row to watch that collision: one line per step, time going down, the head drawn as its state letter. Red rows are the halting collision.</p>
<div id="pgView" style="font-family:var(--mono);font-size:11px;line-height:12px;white-space:pre;overflow-x:auto;border:1px solid var(--line);padding:6px;max-height:520px;overflow-y:auto"></div>
<div class="cap" id="pgCap"></div>
<script>
(function(){
  const M='__M__';
  const R=__ROWS__;
  const T={}; M.split('_').forEach((g,i)=>{for(let r=0;r<2;r++){const t=g.substr(3*r,3); T[i*2+r]= t[2]==='-'?null:[+t[0],t[1]==='R'?1:-1,t.charCodeAt(2)-65];}});
  const tb=document.querySelector('#pgTab tbody');
  function fmt(n){return n.toLocaleString('en-US');}
  R.forEach((r,i)=>{const tr=document.createElement('tr'); tr.style.cursor='pointer';
    if(r.k==='halts') tr.style.color='#c0392b';
    tr.innerHTML=`<td><code>${r.w}</code></td><td>${r.d==='L'?'left':'right'}</td><td>${r.a}</td><td>${r.k}</td><td>${r.cnt?fmt(r.cnt):'never'}</td>`;
    tr.onclick=()=>show(i); tb.appendChild(tr);});
  function show(i){const r=R[i]; const t=r.tape.split('').map(Number); let p=r.p, s=r.s; const lines=[];
    const W=t.length;
    function line(){let o=''; for(let x=0;x<W;x++){ const inW=(x>=r.off&&x<r.off+r.len);
        if(x===p) o+='<b style="color:#c0392b">'+'ABCDEF'[s]+'</b>'; else o+= inW? '<span style="background:#f3d98b">'+(t[x]?'1':'0')+'</span>' : (t[x]?'1':'<span style="opacity:.45">0</span>'); }
      return o;}
    lines.push(line()); let halted=false;
    for(let n=0;n<r.n;n++){ const tr=T[s*2+t[p]]; if(!tr){halted=true;break;} t[p]=tr[0]; p+=tr[1]; s=tr[2]; if(p<0||p>=W) break; lines.push(line()); }
    document.getElementById('pgView').innerHTML=lines.join('\\n')+(halted?'\\n<b style="color:#c0392b">halt: '+'ABCDEF'[s]+' reads 1</b>':'');
    document.getElementById('pgCap').textContent=`The defect ${r.w} (shaded) met by a head moving ${r.d==='L'?'left':'right'} that arrives in state ${r.a}: it ${r.k}. `+(r.cnt?`The run met this ${fmt(r.cnt)} times in 10^10 steps (first at step ${fmt(r.first)}).`:'The run never met this in 10^10 steps.');
  }
  const h=R.findIndex(r=>r.k==='halts'); show(h>=0?h:0);
})();
</script>'''
def section(M,words,cfile,lead):
    C=census(cfile)
    R=rows(M,words,C)
    return HTML.replace('__M__',M).replace('__ROWS__',json.dumps(R,separators=(',',':'))).replace('__LEAD__',lead),R
if __name__=='__main__':
    h,R=section(sys.argv[1],sys.argv[2].split(','),sys.argv[3],'')
    for r in R: print(r['w'],r['d'],r['a'],r['k'],r['cnt'],r['n'])
