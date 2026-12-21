import sys, collections
sys.path.insert(0, sys.argv[1]); import ca_check as C
def depth(t):
    R=list(t); n=len(R)
    for k in range(1,n):
        if R[k]:
            if k&(k-1)==0:
                for i in range(k,n): R[i]^=R[i-k]
            else: return k
    return n
steps=int(sys.argv[2])
for m in C.SIBLINGS:
    ds=collections.Counter(); seq=[]; lens=[]
    for k,w in C.snapshots(m,steps):
        z,first=C.letters(w)
        if len(z)<4: continue
        d=depth(z); seq.append((k,len(z),d,first))
    print(m, len(seq), 'last', seq[-3:], 'depths', collections.Counter(d for _,_,d,_ in seq).most_common(8))
