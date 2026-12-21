import sys,random,collections
exec(open('/tmp/w/fam/randfam.py').read().split("random.seed")[0])
def boundary_kinds(words):
    """words far end first. Run front Q0 +1s until abnormal; during the overflowing +1 record per region boundary
    the exchanges; after it, parse the tape behind each boundary."""
    cells=''.join(words); n=len(cells)
    tape={i-n:int(ch) for i,ch in enumerate(cells) if ch=='1'}
    # boundaries: position of the front cell of each region (region i occupies [start,end]); boundary right of region
    ends=[]; pos=-n
    for w in words: pos+=len(w); ends.append(pos-1)
    pos0=-1
    for it in range(200000):
        snap=dict(tape)
        ex,ok=plus_q0(tape,pos0)
        if not ok: break
    else: return None
    # replay the overflowing +1 from snap with boundary recording
    tape=snap; rec=collections.defaultdict(list)
    endset=set(ends)
    def call_rec(c):
        p=pos0; s=c; pend={}
        while p<=pos0:
            tr=T2[(s,tape.get(p,0))]
            if tr[0]: tape[p]=1
            else: tape.pop(p,None)
            np_=p+tr[1]; ns=tr[2]
            if np_==p-1 and np_ in endset: pend[np_]=ns
            if np_==p+1 and p in endset: rec[p].append((pend.get(p),ns))
            p=np_; s=ns
        return s
    exs=[]
    a=call_rec('D'); exs.append(('D',a))
    a=call_rec('C'); exs.append(('C',a))
    if a=='B': a=call_rec('C'); exs.append(('C',a))
    lo=min(tape)
    out=[]
    for i,e in enumerate(ends):
        post=''.join(str(tape.get(j,0)) for j in range(lo,e+1))
        rd=tparse(post)
        fr=tuple(sorted(set(PN[ROWS[r[-1]][1]] for r in rd))) if rd else ('none',)
        out.append((words[i],tuple(rec[e]),fr))
    return out
random.seed(int(sys.argv[1]))
tab=collections.Counter(); ex={}
for trial in range(int(sys.argv[2])):
    k=random.randint(2,8)
    words=['10']+['1010']*k+[random.choice(['1000','1010','110','110']) for _ in range(random.randint(0,10))]
    out=boundary_kinds(words)
    if out is None: continue
    for i in range(1,len(out)):
        w,rec,fr=out[i]; wb,recb,frb=out[i-1]
        key=(w, recb, frb, '=>', rec, fr)
        tab[key]+=1
for k,v in sorted(tab.items(),key=lambda x:-x[1])[:60]: print(v,k)
print(len(tab))
