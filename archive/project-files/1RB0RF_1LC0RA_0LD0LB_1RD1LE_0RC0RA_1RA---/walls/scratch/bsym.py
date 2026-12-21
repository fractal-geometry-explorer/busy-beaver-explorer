import sys
sys.path.insert(0,'/home/user/bbe/tools/py'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from bbtools.symtm import Config, run, canon, Rep
from gen_cycle import m
from wall_birth import HRE
P=int(sys.argv[1])
s=f"0^inf 1 0 0 (01)^a+10 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 (01)^b+10 0 1 0 1 0 1 0 1 0 1 0 1 1 B> (10)^x+20 0 (10)^y+20 0 {'(10)^1 ' if P else ''}0 (10)^q+100 0 (10)^z+100 0 (10)^w+100 0 (10)^c+300 1 0^inf"
c=Config.parse(s)
def absorb(L):
    # merge literal copies of a rep's word next to it into the rep (both sides), in place
    i=0
    while i<len(L):
        t=L[i]
        if isinstance(t,Rep):
            w=list(t.word); k=len(w); n=t.n
            while i+1+k<=len(L) and all(isinstance(x,int) for x in L[i+1:i+1+k]) and L[i+1:i+1+k]==w:
                del L[i+1:i+1+k]; n=n+1
            while i-k>=0 and all(isinstance(x,int) for x in L[i-k:i]) and L[i-k:i]==w:
                del L[i-k:i]; i-=k; n=n+1
            L[i]=Rep(t.word,n)
        i+=1
def stop(c):
    absorb(c.left); absorb(c.right)
    if c.state!=0: return False
    L=c.left
    if not L or L[-1]!=1: return False
    txt=''
    for t in L:
        if isinstance(t,Rep): txt+=''.join(map(str,t.word))*(t.n.k+sum(30*v for v in t.n.c.values()))
        elif isinstance(t,int): txt+=str(t)
    mm=HRE.search(txt.lstrip('0'))
    return bool(mm and mm.group(1))
try: run(m,c,stop,max_moves=10**7)
except Exception as e:
    print('ERR',e,c.steps,'ABCDEF'[c.state]); print(' '.join(map(str,c.left))[-400:]); print(' '.join(map(str,c.right))[:300]); raise SystemExit
print(s); print(c.steps); print(' '.join(map(str,canon(c.left)))); print(' '.join(map(str,canon(c.right))))
