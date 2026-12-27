"""random walks through the symbolic visits, with a given number of coincidences (a variable that is exactly 0): is a halt reached
from lists with the shapes of the run and all sizes large?  usage: python3 walks.py SEED SECONDS COINCIDENCES B     (1 60 12 3000)"""
import sys,random,time
from tails import *
def pt(l): 
    v={}
    return ' '.join((f'{k}^' if k!='n' else '')+str(c)+''.join(f'+{b if b>1 else ""}{chr(96+v.setdefault(x,len(v)+1)%26)}' for x,b in t) if k=='n' or c>1 or t else k for k,c,t in l)
from collections import Counter
def macro(p):
    """all drain or build visits at once; None when it does not apply"""
    i=0
    while i<len(p) and (p[i][0]=='6' or p[i]==('n',4,())): i+=1
    if i==0 or i+3>len(p)+0 or not(zero(p[i]) and zero(p[i+1])) or p[i-1][0]!='6' or p[0][0]!='6': return
    (dc,dt),r=pop(p[i+2:],True); w=p[i-1]
    if i==1: return [p[1],p[2],it('n',dc+15*w[1],tadd(dt,w[2],15))]+r
    for x,b in w[2]:
        if b%3: raise Split('mod',x,3)
    c0=w[1]%3; n=(w[1]//3,tuple((x,b//3) for x,b in w[2]))
    if n==(0,()): return
    a=p[0]
    return norm([('6',a[1]+2*n[0],tadd(a[2],n[1],2))]+p[1:i-1]+([('6',c0,())] if c0 else [])+p[i:i+2]+[it('n',dc+15*n[0],tadd(dt,n[1],15))]+r)
def walk(p,rnd,co,budget,trace=None):
    """-> (outcome, substitutions)"""
    subs=[]; q=None; ph=0
    for i in range(budget):
        try:
            if q is None:
                m=macro(p)
                if m: p=m; ph+=1; continue
                Q=start(p); 
                if trace is not None: trace.append(p)
                q,l,P=Q; continue
            q,l,P=step(q,l,P,True); h=home(q,l,P)
            if h is not None:
                while h and zero(h[-1]): h.pop()
                p=h; q=None
                if not any(a[2] for a in p): return 'constant',subs,ph
        except Split as s:
            s=s.args; b=branches(s)
            if s[0]=='low': z=b[0] if co>0 and rnd.random()<.25 else b[1]; co-=z is b[0]
            else: z=rnd.choice(b)
            subs.append(z)
            if q is None: p=sub(p,*z)
            else: l=sub(l,*z); P=sub(P,*z)
        except Halt: return 'halt',subs,ph
    return 'open',subs,ph
def orig(p0,subs,val):
    """the sizes at the start, from values of the variables at the end"""
    v=dict(val)
    for x,t,c in reversed(subs): v[x]=c+sum(b*v.setdefault(y,0) for y,b in t)
    return v
def shapes():
    for ln in open('../c/shape_list.txt'):
        a=list(map(int,ln.split())); yield a[0],a[1:]
def make(s,fr):
    v=lambda m=1:((fresh(),m),)
    o=[]
    if fr: o=[('6',3,v())]+[num(4)]*(1+(fr>3))+[('6',1,())]*((fr-1)%3)
    o+=[num(0),num(0),('n',18,v())]
    for a in s:
        o.append(('6',3,v()) if a==-9 else ('n',18,v()) if a==-8 else ('5',2+(a==-5),v(2)) if a in(-5,-55) else num(a))
    return norm(o)
if __name__=='__main__':
    seed,sec,co,B=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    rnd=random.Random(seed); S=list(shapes()); T0=time.time(); C=Counter(); found=0
    while time.time()-T0<sec:
        s=rnd.choice(S)[1]; fr=rnd.randrange(7); p0=make(s,fr)
        r,subs,ph=walk(p0,rnd,co,4000); C[r]+=1; C['phases']+=ph
        if r=='halt':
            print('HALT PATH',pt(p0),'coincidences',sum(1 for x,t,c in subs if not t),flush=True)
            X=[x for a in p0 for x,_ in a[2]]; ok=0
            for _ in range(60):
                v={}
                w={}
                for x,t,c in subs:
                    for y,_ in t: w[y]=1
                for x in list(w)+X: v[x]=rnd.randrange(B,6*B)
                o=orig(p0,subs,v); m=min(a[1]+sum(b*o[x] for x,b in a[2]) for a in p0 if a[2])
                if m>=min(B//6,99999): ok=1; break
            if ok:
                found+=1; C['big halts']+=1
                if found<=3: print('HALT',s,fr,[(a[0],a[1]+sum(b*o[x] for x,b in a[2])) for a in p0],'smallest size',m,flush=True)
    print(seed,co,B,dict(C))
