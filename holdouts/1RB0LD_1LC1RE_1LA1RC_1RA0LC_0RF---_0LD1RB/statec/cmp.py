import sys,re
def load(fn):
    out=[]
    for line in open(fn):
        nb,fp=line.rstrip('\n').split(' ',1)
        parts=fp.split('|')
        bigs=tuple(int(p.split('^')[1][:p.split('^')[1].index('1') if False else None].split('1')[0]) if False else 0 for p in parts[1:])
        out.append(fp)
    return out
def key(fp):
    # first 4 big counts: parse 'word^count' then trailing small cells; count is digits up to first non-digit... counts are decimal followed by small cells string of 0/1 -> ambiguous
    return fp
A=load(sys.argv[1]); B=load(sys.argv[2])
sB=set(B); idx={fp:i for i,fp in enumerate(B)}
hit=[idx.get(fp) for fp in A]
print('real snapshots',len(A),'found in synthetic',sum(h is not None for h in hit))
seq=[h for h in hit if h is not None]
print('monotone order', all(x<y for x,y in zip(seq,seq[1:])))
print('first misses', [i for i,h in enumerate(hit) if h is None][:10])
