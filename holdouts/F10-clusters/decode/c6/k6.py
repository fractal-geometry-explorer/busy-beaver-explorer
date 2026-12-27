import sys,re,collections
def kinks(cells):
    """cells string starting at the left-edge cell -> list alternating [gap, kink, gap, kink, ..., gap]; gap = number of isolated 1s, kink = run length >=2 of 1s; a run of >=2 zeros is written as a negative kink"""
    runs=[(m.group()[0],len(m.group())) for m in re.finditer(r'0+|1+',cells)]
    out=[];g=0
    for s,n in runs:
        if s=='1':
            if n==1: g+=1
            else: out.append(g);out.append(n);g=0
        else:
            if n>=2: out.append(g);out.append(-n);g=0
    out.append(g)
    return out
def load(fn):
    ev=[]
    for l in open(fn):
        a,b=l.split(':'); cells=''
        for tok in b.split():
            s,n=tok.split('^'); cells+=s*int(n)
        ev.append((int(a.split()[0]),kinks(cells.rstrip('0'))))
    return ev
def show(k):
    # compress repeats of (3,[3]) comb
    s=[];i=0
    out=[]
    i=0
    while i<len(k):
        if i%2==0: out.append(f'[{k[i]}]')
        else: out.append('K%d'%k[i] if k[i]>0 else 'Z%d'%(-k[i]))
        i+=1
    t=' '.join(out)
    t=re.sub(r'(?:K3 \[3\] ){3,}',lambda m:'(K3 [3])^%d '%(len(m.group())//7),t)
    return t
if __name__=="__main__":
    ev=load(sys.argv[1])
    lo=int(sys.argv[2]);hi=int(sys.argv[3])
    for t,k in ev[lo:hi]: print(t,show(k)[:int(sys.argv[4]) if len(sys.argv)>4 else 250])
