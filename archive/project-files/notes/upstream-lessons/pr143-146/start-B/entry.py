import sys
def parse(s):
    t={}
    for i,r in enumerate(s.split('_')):
        for b in range(2):
            x=r[3*b:3*b+3]
            t[(i,b)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
    return t
T=sys.argv[1]; q=ord(sys.argv[2])-65; N=int(sys.argv[3]); maxfind=int(sys.argv[4]) if len(sys.argv)>4 else 3
t=parse(T); W=200000; tape=bytearray(2*W); p=W; lo=hi=p
found=0
for i in range(N):
    s=tape[p]
    if q==3 and s==0 and p==lo:
        # D at the left end on blank; decode right side
        seg=tape[p+1:hi+1].decode('latin1') if False else ''.join(map(str,tape[p+1:hi+2]))
        seg=seg.rstrip('0')
        blocks=seg.split('0') if seg else []
        # each digit d is 1^(d+1) 0 ; last block has no trailing 0 recorded after rstrip -> it does have trailing 0
        if blocks and all(len(b)>=1 for b in blocks):
            ds=[len(b)-1 for b in blocks]
            print("step",i,"digits",ds[:60],"len",len(ds)); found+=1
            if found>=maxfind: break
    tr=t[(q,s)]
    if tr is None: print("halt",i); break
    tape[p]=tr[0]; p+=tr[1]; q=tr[2]; lo=min(lo,p); hi=max(hi,p)
