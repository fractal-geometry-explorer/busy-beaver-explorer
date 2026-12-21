# Symbolic enumeration of junk at the word end, 0LB machines (rules of lean/Word.lean `visc`, count form).
import itertools, sys
TOK={'A':[0,0,0],'B':[1,0,0],'D':[1,0,1,0]}
def pas(t,pos,n,out=None):
    """n visits entering at pos; returns ('stop',pos) | ('111',pos); records written blocks in out"""
    while True:
        w=t[pos:pos+5]
        if w[0]==0:
            t[pos]=1; n-=1
            if n==0: return ('stop',pos)
            continue
        if w[2]==0 and not (w[1]==1 and w[2]==1):   # 100 / 110
            b=1 if n%2==0 else 0
            if out is not None: out.append((pos,'B' if b else 'A',n))
            t[pos]=b; t[pos+1]=0; n=(n+1)//2; pos+=3; continue
        if w[1]==0 and w[3]==0:   # 1010
            if out is not None: out.append((pos,'D',n))
            n*=2; pos+=4; continue
        if w[1]==0:   # 1011 -> 0001
            t[pos]=0;t[pos+2]=0;t[pos+3]=1; continue
        return ('111',pos)
LS={'0':[0],'10':[1,0],'00':[0,0]}
def tape(l,toks,pad=40):
    t=list(LS[l])
    for x in toks: t+=TOK[x]
    P=len(t); t+= [1]+[0]*pad
    return t,P
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 64
L=int(sys.argv[2]) if len(sys.argv)>2 else 4
res={}
for k in range(0,L+1):
  for toks in itertools.product('ABD',repeat=k):
    for l in ('0','10','00'):
      junkn=[];dang=[]
      for n in range(1,NMAX+1):
        t,P=tape(l,toks); out=[]
        r=pas(t,0,n,out)
        if r[0]!='stop' or r[1]!=P-1: continue
        junkn.append(n)
        # round r+1: any leftover before, any count
        bad=False
        for l2 in ('0','10','00'):
          for n2 in range(1,2*NMAX+8):
            t2=list(LS[l2])+t[:]
            q=pas(t2,0,n2)
            if q[0]=='111': bad=True;break
          if bad:break
        if bad: dang.append(n)
      if junkn: res[(''.join(toks),l)]=(junkn,dang)
for (toks,l),(j,d) in sorted(res.items(),key=lambda x:(len(x[0][0]),x[0])):
    print(f"{l:>2}|{toks:<6} junk n={j[:12]}{'...' if len(j)>12 else ''}  dangerous n={d[:12]}")
