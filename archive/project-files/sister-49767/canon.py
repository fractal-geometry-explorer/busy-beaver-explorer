"""For a concrete rebuild, list header visits as (digits consumed q, suffix, header, rest-check, n_v, V value)."""
import sys, val
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import map as Mp
def visits(H,n,N):
    left=val.rb.encode(N,"1"); tape=left+"00"+H+"11"*n+"1"
    t={i:int(ch) for i,ch in enumerate(tape)}
    pos=len(left)+2; st=3; out=[]
    r=val.rb.rebuild(H,n,N); L0=N.bit_length()-1
    for s in range(r[1]+1):
        g=lambda i:t.get(i,0)
        if st==3 and g(pos-1)==0 and g(pos-2)==0 and "".join(str(g(pos+i)) for i in range(7)) in val.HD:
            lo=min(k for k,v in t.items() if v); hi=max(k for k,v in t.items() if v)
            L="".join(str(g(i)) for i in range(lo,pos-2)); Rr="".join(str(g(i)) for i in range(pos+7,hi+1))
            r5=(pos-2-1)%5
            body=L[:len(L)-r5] if r5 else L; suf=L[len(L)-r5:] if r5 else ''
            words=[body[i:i+5] for i in range(1,len(body),5)]
            std=all(w in('00000','00001') for w in words)
            U=int("".join(w[-1] for w in words) or "0",2) if std else None
            q=L0-len(words)
            pairs=[Rr[i:i+2] for i in range(0,len(Rr)-1,2)]
            okV=all(p in('01','11') for p in pairs) and len(Rr)%2==1 and Rr[-1]=='1'
            V=sum((1<<i) for i,p in enumerate(pairs) if p=='01') if okV else None
            hd=val.HD.index("".join(str(g(pos+i)) for i in range(7)))
            rest=N>>q & ((1<<(L0-q))-1)
            tag='=' if U==rest else ('-1' if U is not None and U==rest-1 else ('?' if std else 'X'))
            out.append((s,q,suf,hd,tag,len(pairs) if okV else None,V))
        tr=val.T[(st,t.get(pos,0))]
        if tr is None: return out,'HALT'
        t[pos]=tr[0]; pos+=tr[1]; st=tr[2]
    return out,r
if __name__=="__main__":
    H=sys.argv[1]; n=int(sys.argv[2]); N=int(sys.argv[3],0)
    print(Mp.walk(val.HD.index(H),N))
    o,r=visits(H,n,N)
    for x in o:
        s,q,suf,hd,tag,nv,V=x
        print(f"{s:>7} q={q:<3} {suf:>4}/H{5+2*hd} rest{tag:<2} nV={nv} V={V} " + (f"2^nV-V={(1<<nv)-V}" if V is not None else ""))
