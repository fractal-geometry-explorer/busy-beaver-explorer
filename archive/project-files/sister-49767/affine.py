import sys
sys.path.insert(0,'.')
import shapes
def pv(p):  # pairs string -> (value, nbits)
    ps=[p[i:i+2] for i in range(0,len(p),2)]
    assert all(x in ('01','11') for x in ps), p
    return sum((1<<k) for k,x in enumerate(ps) if x=='01'), len(ps)
SUFS=None
def table(suf,hdr,depth=6,imax=3,pre=None):
    res={}
    shapes.setsuf(SUFS if SUFS else (['1000','0000'] if pre is None else ['1000','0000','']))
    for i in range(imax+1):
        vp='11'*i+'01' if pre is None else pre.replace('I','01'*i)
        for k,v in shapes.go("",suf,hdr,vp,maxdepth=depth,out=[]):
            if v[0]!='to' or k[1]!=vp: continue
            ld,s2,h2,vp2=v[1]
            if len(vp2)%2: print('odd',k,v); continue
            val,nb=pv(vp2)
            if pre is None: a=2**(nb-i-1); b=val-a*2**i
            else:
                # input V = 7 + 32*(2^i - 1) + 2^(6+i) R  (the A->S prefix 0101011111 (01)^i 11 R)
                vin0=7+32*(2**i-1); a=2**(nb-6-i); b=val-a*vin0

            res.setdefault(k[0],[]).append((i,s2,h2,ld,a,b,v[2]))
    for d,rows in res.items():
        ok=len(set((r[1],r[2],r[3],r[4],r[5]) for r in rows))==1
        r=rows[0]
        print(f"{suf}/{hdr} digits[{' '.join(d[j:j+5] for j in range(0,len(d),5))}] -> {r[1] or 'tick'}/{r[2]} left+[{r[3]}]  V -> {r[4]}*V + {r[5]}  {'(same for i<=%d)'%imax if ok else 'DIFFERS '+str(rows)}  steps i=0: {rows[0][6]}")
if __name__=="__main__":
    table(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 6, pre=sys.argv[4] if len(sys.argv)>4 else None)
