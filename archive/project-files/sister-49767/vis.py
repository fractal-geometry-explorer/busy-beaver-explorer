import sys, passes2, val
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import map as Mp
H=sys.argv[1]; n=int(sys.argv[2]); N=int(sys.argv[3],0); lim=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
print(Mp.walk(Mp.HDR.index(H),N))
rb=passes2.rb
left=rb.encode(N,"1"); tape=left+"00"+H+"11"*n+"1"
c=rb.setup(tape,len(left)+2); last=None; cnt=0
r=rb.rebuild(H,n,N)
while c.steps<r[1] and cnt<lim:
    c.direct(1)
    if c.state==3 and "".join(str(c.get(c.pos+i)) for i in range(7)) in val.HD and c.get(c.pos-1)==0 and c.get(c.pos-2)==0:
        gl=2
        while c.get(c.pos-gl-1)==0 and gl<6: gl+=1
        # choose the gap so that the left is word-aligned with the sentinel? print both 2 and gl
        print(f"{c.steps:>7} g{gl} | "+passes2.snap(c,2)); cnt+=1
