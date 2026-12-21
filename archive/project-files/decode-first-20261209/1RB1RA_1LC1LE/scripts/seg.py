# word-level segment checker: left word (nearest first) + frame L, right word (head first) + frame R
from tm import T
def run(lw, rw, st, end_lw, end_rw, end_st, maxn=10000):
    # tape: list positions; left frame cells marked 'L', right frame 'R'
    left=list(lw); right=list(rw)
    cells=[ 'L' ]*0
    tape=list(reversed(left))+right
    h=len(left)
    n=0
    lo=0; hi=len(tape)-1
    S="ABCDEF".index(st)
    while True:
        # check end condition
        cur_l=list(reversed(tape[lo:h])); cur_r=tape[h:hi+1]
        if n>0 and "ABCDEF"[S]==end_st and cur_l==list(end_lw) and cur_r==list(end_rw):
            return n
        if n>=maxn: return None
        if h<lo or h>hi: return None   # would read frame
        r=tape[h]
        if (S,r) not in T: return None
        w,d,ns=T[(S,r)]; tape[h]=w; h+=d; S=ns; n+=1
        if h<lo or h>hi:
            # head moved onto frame: allowed only as final position check
            cur_l=list(reversed(tape[lo:h])) if h>=lo else None
            if h==lo-1:
                # head on first frame cell of L: represent as lcfg? not supported
                pass
            if "ABCDEF"[S]==end_st and h==hi+1 and list(reversed(tape[lo:h]))==list(end_lw) and end_rw==[]:
                return n
            return None
