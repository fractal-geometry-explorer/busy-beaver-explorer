import sys,re
W=['0001','001','1110','110']
def toks(s):
    out=[];i=0
    while i<len(s):
        for w in W:
            if s.startswith(w,i): out.append(w); i+=len(w); break
        else: out.append(s[i]); i+=1
    return out
lastt=-10**18; prev=None
for line in sys.stdin:
    p=line.split(); t=int(p[0])
    if t-lastt<200000: lastt=t; continue
    lastt=t
    tape=p[-1].replace('|','').strip('0')
    T=toks(tape)
    # find first '1110'
    i0=T.index('1110'); pre=''.join(T[:i0])
    ent=[];j=i0
    while j<len(T) and T[j]=='1110':
        n=0;j+=1
        while j<len(T) and T[j]=='110': n+=1;j+=1
        ent.append(n)
    rest=''.join(T[j:])
    # last entry = counter (big); print
    L=ent
    nz=0
    while nz<len(L) and L[nz]==0: nz+=1
    print(t,'pre=%s zeros=%d n=%d'%(pre,nz,len(L)),'list:',L[nz:nz+8],'...',L[-6:],'rest=',rest[:30])
    if prev is not None:
        # match: new list (after zeros) vs prev+2
        a=[x+2 for x in prev]
        b=L
        # find offset where b ends match a's prefix
        best=None
        for off in range(0,len(b)):
            m=0
            while off+m<len(b) and m<len(a) and b[off+m]==a[m]: m+=1
            if best is None or m>best[1]: best=(off,m)
        print('    match prev+2 at offset',best[0],'length',best[1],'of prev',len(prev),'; prev tail',prev[best[1]-2:best[1]+3] if best[1]>=2 else prev[:5], 'new tail', L[best[0]+best[1]-2:])
    prev=L
