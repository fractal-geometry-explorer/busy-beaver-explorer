import sys; sys.path.insert(0,'.')
from group_macro import *
import subprocess
N0=874000000
p=subprocess.Popen(['/tmp/tmrun',M,'874900000','at','B','R','1000000000'],stdout=subprocess.PIPE,text=True)
for line in p.stdout:
    if line[:1].isdigit() and int(line.split()[0])>=N0: fr=frame_from_tmrun_line(cells_of(line)); break
p.kill()
gs,Y=cs_from_bright(*fr)
for k in range(40):
    r=core(gs)
    if r[0]=='overflow':
        _,pre,g=r
        print('OVERFLOW pass',k,'pre(nearest first) =',fmt(list(reversed(pre))),' g=',g, 'Y=',ystr(Y)[:30])
        gs,Y,st=overflow(pre,g,Y)
        print('  after: gs=',fmt(list(reversed(gs))),' Y=',ystr(Y)[:120])
        R=''.join(''.join(map(str,cvtok(x))) for x in reversed(pre))
        print('  CvL(pre) =',R[:120])
        break
    gs=r[1] if r[0]=='ok' else gs
    if r[0]=='ok': gs,Y,st=end_transition(gs,Y)
old=list(reversed(pre))
toks=[''.join(map(str,cvtok(x))) for x in old]
import bisect, collections, os
cum=[0]
for t in toks: cum.append(cum[-1]+len(t))
Y0=None
def decomp(ys):
    s=ys[:-1]; i=0
    if s=='01'*(len(s)//2): return ('NORMAL',len(old))
    while i<len(s) and i<len(Y0) and s[-1-i]==Y0[-1-i]: i+=1
    pos=len(Y0)-i  # position in Y0 where common suffix starts
    c=pos-H0+C0     # coordinate in CvL
    if c<=0: return s[:len(s)-i]+Y0[pos:pos-c], 0
    j=bisect.bisect_right(cum,c)-1
    off=c-cum[j]
    # normalize so the prefix ends at a token boundary: prefix = s[:len(s)-i] + Y0[pos: pos+(len(toks[j])-off)]
    if j>=len(toks): return (s[:len(s)-i]+"|END", len(old))
    if 0: print("FAIL", s[-60:], "|", Y0[-60:], len(s), len(Y0)); raise SystemExit
    k=len(toks[j])-off if off>0 else 0
    pre=s[:len(s)-i]+Y0[pos:pos+k]
    return pre, j+(1 if off>0 else 0)
trans=collections.Counter()
def ystr(Y):
    out=[]
    for x in Y:
        if isinstance(x,int): out.append(str(x))
        elif isinstance(x,Rep): out.append(''.join(map(str,x.word))*int(x.n))
        elif isinstance(x,Blank): out.append('_')
        else: out.append('?')
    return ''.join(out)
K=7000
for k2 in range(K):
    r=core(gs)
    if r[0]=='overflow':
        _,pr,g2=r; gs,Y,st=overflow(pr,g2,Y); Y0=ystr(Y)[:-1]
        CV=''.join(toks)
        best=max(((h,c0) for h in range(0,30) for c0 in range(0,30)), key=lambda hc: (Y0[hc[0]:hc[0]+400]==CV[hc[1]:hc[1]+400], -hc[0]))
        pass #print('Y0 head',Y0[:40],'CV head',CV[:40],'match h,c0',best, Y0[best[0]:best[0]+400]==CV[best[1]:best[1]+400])
        H0,C0=best
        print('overflow at',k2,fmt(list(reversed(pr))),g2,'->',fmt(list(reversed(gs)))); continue
    d=decomp(ystr(Y))
    if r[0]=='ok':
        out=r[1]; gs,Y,st=end_transition(out,Y); d2=decomp(ystr(Y))
        key=('ok',d[0][:30], fmt([old[d[1]]]) if d[1]<len(old) else None,'->',d2[0][:30],d2[1]-d[1],fmt(list(reversed(out[:3]))),'=>',fmt(list(reversed(gs[:4]))))
    else:
        _,P,rr=r
        reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
        ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        d2=decomp(ystr(Y))
        key=('Eend',P,d[0][:30], fmt([old[d[1]]]) if d[1]<len(old) else None,'->',d2[0][:30],d2[1]-d[1],fmt(list(reversed(rr[:2]))),'=>',fmt(list(reversed(gs[:4]))))
    trans[key]+=1
    if 'Y_' not in os.environ and k2<0: pass
print('stopped at',k2)
for c,n in sorted(trans.items(),key=lambda x:-x[1]): print(n,c)
