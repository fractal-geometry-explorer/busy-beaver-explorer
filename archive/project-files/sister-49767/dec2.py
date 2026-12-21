import sys, val
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import map as Mp
def show(H,n,N,every=False):
    h=val.HD.index(H); print("walk",Mp.walk(h,N), "N",bin(N))
    left=val.rb.encode(N,"1"); tape=left+"00"+H+"11"*n+"1"
    t={i:int(ch) for i,ch in enumerate(tape)}
    pos=len(left)+2; st=3; last=None
    r=val.rb.rebuild(H,n,N)
    for s in range(r[1]+1):
        g=lambda i:t.get(i,0)
        if st==3 and g(pos-1)==0 and g(pos-2)==0 and "".join(str(g(pos+i)) for i in range(7)) in val.HD:
            lo=min(k for k,v in t.items() if v); hi=max(k for k,v in t.items() if v)
            L="".join(str(g(i)) for i in range(lo,pos-2)); Rr="".join(str(g(i)) for i in range(pos+7,hi+1))
            r5=(pos-2-1)%5
            body=L[:len(L)-r5] if r5 else L; suf=L[len(L)-r5:] if r5 else ''
            words=[body[0]]+[body[i:i+5] for i in range(1,len(body),5)]
            pairs=[Rr[i:i+2] for i in range(0,len(Rr)-1,2)]
            key=(suf,)
            if every or suf=='' :
                print(f"{s:>7} {' '.join(words)} |{suf}| 00 D> {g(pos+5)}{g(pos+6)} {' '.join(pairs)} {Rr[-1] if len(Rr)%2 else ''}")
        tr=val.T[(st,t.get(pos,0))]
        if tr is None: print("HALT"); return
        t[pos]=tr[0]; pos+=tr[1]; st=tr[2]
H=sys.argv[1]; n=int(sys.argv[2]); N=int(sys.argv[3],0); show(H,n,N, len(sys.argv)>4)
