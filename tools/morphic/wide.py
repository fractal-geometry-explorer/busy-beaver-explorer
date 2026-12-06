# wide.py MACHINE : phase-pair search with block views of 3 and 4 cells (all offsets, both directions), longer images
import sys,gzip,json,collections,os
sys.setrecursionlimit(20000)
from solve import solve
import rec
SNAPS=os.environ['MORPH_SNAPS']
def blocks(w,b,o): return tuple(w[o+i*b:o+(i+1)*b] for i in range((len(w)-o)//b))
def views(w):
    for d,ww in (('f',w),('r',w[::-1])):
        yield d+'b1', ww
        for b in (2,3,4):
            for o in range(b): yield '%sb%do%d'%(d,b,o), blocks(ww,b,o)
def img(s,x):
    o=[]
    for t in x:
        if t not in s: return None
        o.append(s[t] if isinstance(s[t],str) else ''.join(s[t]))
    return ''.join(o)
def flat(x): return x if isinstance(x,str) else ''.join(x)
def chain(seq,nu,s,j,pl,J=16):
    # how many times s iterates: s(view(v)) (dropping up to 2 letters at each end) is again a later snapshot, up to J cells of junk
    L=1
    while L<6:
        x=dict(views(seq[j][1]))[nu]; nxt=None
        for a in range(3):
            for b in range(3):
                im=img(s,x[a:len(x)-b])
                if not im: continue
                for l in range(j+1,len(seq)):
                    y=flat(dict(views(seq[l][1]))[nu])
                    if len(y)>len(im)+2*J: break
                    k=y.find(im)
                    if 0<=k<=J and len(y)-k-len(im)<=J: nxt=l; break
                if nxt: break
            if nxt: break
        if not nxt: return L
        L+=1; j=nxt
    return L
def primitive(s,b):
    # incidence graph a -> letters of s(a); require strong connectivity on all letters (irreducible substitution)
    E={a:set(flat(w)[i:i+b] for i in range(0,len(flat(w)),b)) for a,w in s.items()}
    A=set(E)
    if len(A)<2: return False
    for a0 in A:
        seen={a0};st=[a0]
        while st:
            x=st.pop()
            for y in E.get(x,()):
                if y in A and y not in seen: seen.add(y); st.append(y)
        if seen!=A: return False
    return True
def main(m,maxpairs=150):
    groups=collections.defaultdict(list)
    for l in gzip.open(os.path.join(SNAPS,m+'.txt.gz'),'rt'):
        f=l.split()
        if len(f)==5: groups[f[1]+f[2]].append((int(f[0]),f[4]))
    found=[]
    for g,L in groups.items():
        seq=[];last=None
        for st,w in L:
            if w!=last: seq.append((st,w)); last=w
        idx=[];nl=60
        for i,(st,w) in enumerate(seq):
            if len(w)>=nl: idx.append(i); nl=int(len(w)*1.3)+1
        for i in idx:
            u=seq[i][1]; tried=0
            if (rec.Nall(u,8,10) or 99)<=2: continue
            for j in range(i+1,len(seq)):
                v=seq[j][1]; r=len(v)/len(u)
                if r<1.15: continue
                if r>10: break
                tried+=1
                if tried>maxpairs: break
                for (nu,xu),(nv,xv) in zip(views(u),views(v)):
                    b=1 if nu.endswith('b1') else int(nu[2])
                    rr=solve(xu,xv,JP=8//b+1,LMX=(12 if b==1 else 8),budget=4000,minratio=1.15)
                    if rr:
                        if len(found)>=20: return found
                        pl,s,q=rr
                        # reject copies of a periodic bulk: some letter fixed by s makes up most of u
                        c=collections.Counter(xu)
                        if any(s.get(a)==(a if isinstance(xv,str) else (a,)) and k>0.5*len(xu) for a,k in c.items()): continue
                        if not primitive(s,b): continue
                        L=chain(seq,nu,s,j,pl)
                        if L<2: continue
                        found.append(dict(chain=L,group=g,view=nu,i=i,j=j,lu=len(u),lv=len(v),P=pl,Q=q,s={str(a):''.join(x) for a,x in s.items()}))
    return found
if __name__=='__main__':
    print(json.dumps({'m':sys.argv[1],'found':main(sys.argv[1],int(os.environ.get('MAXPAIRS','150')))}))
