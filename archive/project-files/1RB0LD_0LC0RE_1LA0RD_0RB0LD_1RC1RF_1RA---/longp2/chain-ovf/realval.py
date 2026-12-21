"""Check the symbolic break table against the run's real overflows (preov tapes)."""
import sys,os,collections
exec(open('/tmp/w/rr/runpre.py').read().split("for li in range")[0])
sys.path.insert(0,'/tmp/w/bt')
import btable as bt
CACHE={}
def entry(K,w,j):
    key=(K,w,j)
    if key not in CACHE: CACHE[key]=bt.run_all(w,j,K)
    return CACHE[key]
def scripts(ex):
    """split exchanges into Q0 scripts: returns (normal count, break answer or None, rest after break)"""
    i=0;n=0
    while i<len(ex):
        if ex[i]==('D','B') and i+1<len(ex):
            if ex[i+1]==('C','E'): n+=1; i+=2; continue
            if ex[i+1]==('C','B') and i+2<len(ex) and ex[i+2]==('C','E'): n+=1; i+=3; continue
            if ex[i+1][0]=='C': return n,ex[i+1][1],ex[i+2:]
        return n,('odd',ex[i:i+3]),ex[i:]
    return n,None,[]
res=collections.Counter(); fails=[]
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    t0=find_start(li)
    if t0 is None: res['nostart']+=1; continue
    tape,p,s,lo,hi=load(li)
    for _ in range(t0): p,s=step(tape,p,s)
    B0=p; b=p-2
    pre=''.join(str(tape.get(i,0)) for i in range(lo,b+1))
    words=['10']; ends=[lo+1]; i=lo+2
    while i<=b:
        for w in ('1000','1010','110'):
            if pre.startswith(w,i-lo): i+=len(w); ends.append(i-1); words.append(w); break
        else: break
    if i<=b: res['pre not tokenised']+=1; continue
    endset=set(ends); rec=collections.defaultdict(list); rect=collections.defaultdict(list); pend={}
    t=0; ov=False
    while t<3000000:
        np_,ns=step(tape,p,s); t+=1
        if np_==p-1 and np_ in endset: pend[np_]=ns
        if np_==p+1 and p in endset: rec[p].append((pend.get(p),ns)); rect[p].append(t)
        if np_<lo: ov=True
        p,s=np_,ns
        if ov and p==B0: break
    else: res['no return']+=1; continue
    L=min(tape); post=''.join(str(tape.get(j,0)) for j in range(L,b+1))
    # top run: regions 1..k of 1010 directly over the far end
    k=1
    while k<len(words) and words[k]=='1010': k+=1
    P=post[:ends[k-1]-L+1]; K=('D',3,''); ok=True; why=None; absorbed_at=None
    for i in range(k,len(words)):
        w=words[i]; nb,brk,rest=scripts(rec[ends[i-1]])
        # time of the behind's break, and incoming scripts completed before it
        tb=rect[ends[i-1]][len(rec[ends[i-1]])-len(rest)-1]
        fr=[x for x,tt in zip(rec[ends[i]],rect[ends[i]]) if tt<tb]
        nin,_,_=scripts(fr)
        _,brkin,_=scripts(rec[ends[i]])
        if brk is None: ok=False; why=('behind did not break',i); break
        if brk!=K[0]: ok=False; why=('break answer',i,brk,K); break
        b0=1 if w=='1010' else 0
        if w=='110': j=nb-3*nin
        else:
            j=nb-(b0+nin)//2
            if (b0+nin)%2!=1: ok=False; why=('digit not 1 at overflow',i); break
            w='1010'
        outs=[o for o in entry(K,w,j) if 'bad' not in o and all(P.endswith(e.split(':')[1]) for e in o['exp'][:1])]
        bads=[o for o in entry(K,w,j) if 'bad' in o]
        if bads or not outs: ok=False; why=('no entry',i,w,j,K,len(bads)); break
        cs=set((o['cells'],len(o['exp'][0].split(':')[1]) if o['exp'] else 0,o['ex'],o['normal']) for o in outs)
        if len(cs)>1: ok=False; why=('ambiguous',i,cs); break
        cells,ne,ex,normal=cs.pop()
        xl=set(o['xlog'] for o in outs if not o['exp'])
        if xl and tuple(rest[:len(min(xl,key=len))]) not in xl: res['xlog mismatch']+=1
        P=P[:len(P)-ne]+cells
        res[('entry',K,w,j,normal)]+=1
        if normal:
            if brkin is not None: ok=False; why=('table says absorbed, real front broke',i); break
            absorbed_at=i; break
        a=ex[-1][1]
        if brkin!=a: ok=False; why=('answer',i,a,brkin); break
        sp=bt.split(cells,None) if False else None
        K=(a, [x for x in outs][0]['xp'] if False else K[1], '')
        # next kind protocol from the table's own split of the output
        o=outs[0]; spl=bt.split(o['cells'],o['xp'])
        K=(a,spl[0][1],spl[0][0])
    if ok:
        if absorbed_at is None:
            res['match' if post==P else 'tape differs']+=1
            if post!=P: fails.append((li,'tape',len(P),len(post)))
        else:
            rest=post[len(P):]; wr=words[absorbed_at+1:]
            okr=len(rest)==sum(map(len,wr)) and all(rest[sum(map(len,wr[:x])):sum(map(len,wr[:x+1]))] in ('1000','1010','110') for x in range(len(wr)))
            res['match up to absorption, Q0 rows in front' if post.startswith(P) and okr else 'absorbed tape differs']+=1
    else:
        res['fail']+=1; fails.append((li,why))
for k_,v in sorted(res.items(),key=str): print(v,k_)
for f in fails[:15]: print(f)
