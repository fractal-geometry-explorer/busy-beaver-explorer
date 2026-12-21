"""busycoq #152 word map (Words473), ported from the Coq file, for validating the fitter."""
D,o,i='D','o','i'
def stepa(a,c): return 2*a-2 if c==D else (2*a if c==o else (a-1)//2)
def stepo(a,c): return (i if a%2==0 else o) if c==i else c if c!=i else c
def okc(a,c): return a>=7 if c==i else a>=3
def bits(a):
    out=[]
    while a>=2: out.append(o if a%2==0 else i); a//=2
    return out
def phi(T,a0=4):
    a=a0; out=[]; legal=True; margin=10**9
    for c in T:
        if not okc(a,c): legal=False
        margin=min(margin,a-(7 if c==i else 3))
        out.append(stepo(a,c) if c==i else (D if c==D else c)); a=stepa(a,c)
    # Coq: stepo a c = for Li: if even a then Li else Lo; for others: LD  (o becomes D!)
    return out,a,legal,margin
