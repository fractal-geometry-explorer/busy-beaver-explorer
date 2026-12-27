import sys, subprocess, collections, json, os
def parse_tm(s):
    T={}
    for i,blk in enumerate(s.split('_')):
        for r in range(2):
            t=blk[3*r:3*r+3]
            T[(chr(65+i),r)] = None if t[2]=='-' else (int(t[0]), 1 if t[1]=='R' else -1, t[2])
    return T
def certify(T, d, Lseq, inp, out, Rseq):
    """Shepherdson local check for one cell. d=+1 for a rightward sweep.
    Lseq: crossing states at the entry-side boundary (time order), Rseq: at the far side."""
    sym=inp; st=Lseq[0]; li=1; ri=0
    while True:
        tr=T[(st,sym)]
        if tr is None: return 'halt'
        w,mv,ns=tr; sym=w
        if mv==d:   # leaves through far side
            if ri>=len(Rseq) or Rseq[ri]!=ns: return False
            ri+=1
            if ri==len(Rseq): return li==len(Lseq) and sym==out
            st=Rseq[ri]; ri+=1
        else:
            if li>=len(Lseq) or Lseq[li]!=ns: return False
            li+=1
            if li==len(Lseq): return False
            st=Lseq[li]; li+=1
def certify_turn(T, d, sin, inp, out, sout):
    """A turn tile: the turning cell of a sweep in direction d; the near boundary is crossed by sin then sout
    (time order), the far boundary never."""
    s=sin+sout; sym=inp; i=0
    while i<len(s):
        tr=T[(s[i],sym)]
        if tr is None: return 'halt'
        w,mv,ns=tr; sym=w
        if mv==d or i+1>=len(s) or s[i+1]!=ns: return False
        i+=2
    return sym==out
def turns(tm, N=30000000, H=8, minlen=30):
    """The turn tiles of the run: dicts d (direction of the arriving sweep), L (its crossing sequence beside the
    turning cell), i, o (the cell before and after), R (the leaving sweep's sequence), n (count)."""
    o=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'xseq'),tm,str(N),str(H),str(minlen)],capture_output=True,text=True,env={'DUMP':'1'}).stdout
    return [dict(d=p[1],L=p[2],i=int(p[3]),o=int(p[5]),R=p[6],n=int(p[7][1:])) for p in (l.split() for l in o.splitlines()) if p[0]=='C']
def run(tm, N=30000000, H=8, minlen=30):
    o=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'xseq'),tm,str(N),str(H),str(minlen)],capture_output=True,text=True,env={'DUMP':'1'}).stdout
    tr=[]
    for line in o.splitlines():
        p=line.split()
        if p[0]=='T':
            tr.append(dict(d=p[1],L=p[2],i=int(p[3]),o=int(p[5]),R=p[6],n=int(p[7][1:])))
    return tr, [l for l in o.splitlines() if not l.startswith(('T ','C '))]
def cycles(edges, maxlen=24):
    # edges: list of (u,v,i,o,n); simple cycles via DFS from each min node
    adj=collections.defaultdict(list)
    for e in edges: adj[e[0]].append(e)
    nodes=sorted(adj); res=[]
    for s in nodes:
        stack=[(s,[],set([s]))]
        while stack:
            u,path,seen=stack.pop()
            for e in adj[u]:
                v=e[1]
                if v==s: res.append(path+[e])
                elif v>s and v not in seen and len(path)<maxlen:
                    stack.append((v,path+[e],seen|{v}))
    return res
if __name__=='__main__':
    tm=sys.argv[1]; T=parse_tm(tm)
    tr,stats=run(tm, int(sys.argv[2]) if len(sys.argv)>2 else 30000000)
    print('\n'.join(stats))
    bad=[t for t in tr if certify(T, 1 if t['d']=='R' else -1, t['L'], t['i'], t['o'], t['R']) is not True]
    print('certified', len(tr)-len(bad), 'of', len(tr), 'bad', bad[:3])
    for d in 'RL':
        E=[(t['L'],t['R'],t['i'],t['o'],t['n']) for t in tr if t['d']==d]
        cs=cycles(E)
        cs.sort(key=lambda c:-min(e[4] for e in c))
        print(d,'sweep: states',len({e[0] for e in E}|{e[1] for e in E}),'transitions',len(E),'cycles',len(cs))
        for c in cs[:6]:
            i=''.join(str(e[2]) for e in c); o=''.join(str(e[3]) for e in c)
            if d=='L': i,o=i[::-1],o[::-1]
            print('   ',i,'->',o,' min traffic',min(e[4] for e in c),' states',' '.join(e[0] for e in c))
