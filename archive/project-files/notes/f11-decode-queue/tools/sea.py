import sys, subprocess, collections
def prim(w):
    for p in range(1,len(w)+1):
        if len(w)%p==0 and w[:p]*(len(w)//p)==w: return w[:p]
def canon(w):
    w=prim(w); return min(w[i:]+w[:i] for i in range(len(w)))
def analyse(t, maxp=16):
    n=len(t); best=[None]*n  # (p, word)
    for p in range(1,maxp+1):
        i=0
        while i+p<n:
            if t[i]==t[i+p]:
                j=i
                while j+p<n and t[j]==t[j+p]: j+=1
                L=j-i+p   # cells i..j+p-1 periodic
                if L>=max(4*p,16):
                    w=canon(t[i:i+p])
                    if len(w)==p:
                        for k in range(i,i+L):
                            if best[k] is None: best[k]=w
                i=j+1
            else: i+=1
    c=collections.Counter(best)
    return c
def run(m, steps):
    out=subprocess.run(['./sim',m]+[str(s) for s in steps],capture_output=True,text=True).stdout.split('\n')
    res=[]
    for k in range(0,len(out)-1,2):
        h=out[k].split()
        if h[0]!='T': res.append((h,None)); break
        res.append((h,out[k+1]))
    return res
if __name__=='__main__':
    m=sys.argv[1]; steps=[int(float(x)) for x in sys.argv[2:]] or [10**7,10**8]
    for h,t in run(m,steps):
        if t is None: print(h); continue
        c=analyse(t); n=len(t)
        top=[(w if w else '-', round(100*v/n,1)) for w,v in c.most_common(5)]
        print(f"step={h[1]} len={n} head={h[2]}({100*int(h[2])//n}%) st={h[3]} :", top)
