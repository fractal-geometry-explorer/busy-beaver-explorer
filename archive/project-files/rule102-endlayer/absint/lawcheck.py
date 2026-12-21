"""Concrete law-only G (same cases as absint.py) against the machine's G on reachable tails and their suffixes."""
import sys, pickle, random, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES
from endlayer import END, fmt, regular
MI = int(sys.argv[2]) if len(sys.argv)>2 else 0
M = FastModel(MACHINES[MI])
class Unc(Exception): pass
def ones(k): return ((1,3),)*k
def sh(s,d): return s if s==END else s+d
def fz(h, yr):
    if not yr: return h[:-1] + ((h[-1][0], END),)
    return h + yr
def Gl(t):
    if len(t)==1:
        m=t[0][0]
        return ones((m-1)//2)+((2,3),(2,END)) if m%2 else ones(m//2)+((2,END),)
    a=t[0]
    if regular(a):
        p=t[1]; y=t[2:]; m,s=p; pre=ones((a[0]-1)//2)
        if not y:
            if s!=END: raise Unc(('2short',fmt(t)))
            return pre+((m+2,3),(2,END))
        c,s0=y[0]; yr=y[1:]
        if s==3: return pre+((m+2,3),)+Gl(y)
        if s==0:
            gg=Gl(Gl(y)); return pre+((gg[0][0]+m+1,gg[0][1]),)+gg[1:]
        if s==2 and c==1:
            if not yr: return pre+((m+2,3),(2,3),(2,END))
            gg=Gl(Gl(yr)); return pre+((m+2,3),(gg[0][0]+1,gg[0][1]))+gg[1:]
        if s==5:
            return fz(pre+((m+2,3),)+(((3,sh(s0,-1)),) if c==1 else ((3,0),(c-1,s0))), yr)
        if s==2:
            return fz(pre+((m+2,3),)+(((1,sh(s0,2)),) if c==2 else ((1,3),(c-2,s0))), yr)
        raise Unc(('2',fmt(t[:3])))
    m,s=a; y=t[1:]; c,s0=y[0]; yr=y[1:]
    if m%2 and s==0: return fz(ones((m-1)//2)+(((1,sh(s0,2)),) if c==1 else ((1,3),(c-1,s0))), yr)
    if m%2 and s==2:
        gg=Gl(Gl(y)); return ones((m-1)//2)+((gg[0][0]+1,gg[0][1]),)+gg[1:]
    if m%2 and s==5: return ones((m-1)//2)+((2,3),)+Gl(y)
    if m%2==0 and s==3 and y[0]==(1,0): return 'HALT'
    if m%2==0 and s==3: return fz(ones(m//2-1)+(((1,3),(3,sh(s0,-1))) if c==1 else ((1,3),(3,0),(c-1,s0))), yr)
    if m%2==0 and s==2: return fz(ones(m//2)+(((1,sh(s0,2)),) if c==1 else ((1,3),(c-1,s0))), yr)
    if m%2==0 and s==5: return ones(m//2-1)+((1,3),(2,2))+y
    raise Unc(('1',fmt(t[:2])))
seen = pickle.load(open('/mnt/project-files/rule102-endlayer/' + (sys.argv[3] if len(sys.argv)>3 else 'seen300k.pkl'),'rb'))
rng=random.Random(1); st=collections.Counter(); bad=[]
L=list(seen); rng.shuffle(L)
for t in L[:int(sys.argv[1])]:
    for i in range(len(t)):
        y=t[i:]
        try: g=Gl(y)
        except Unc as e: st[('unc',)+e.args[0][:1]]+=1; continue
        except (TypeError,IndexError): st['err']+=1; continue
        r=M.G(y)
        if g==r: st['ok']+=1
        else:
            st['WRONG']+=1
            if len(bad)<8: bad.append((fmt(y),fmt(r),fmt(g)))
print(st); [print(b) for b in bad]
