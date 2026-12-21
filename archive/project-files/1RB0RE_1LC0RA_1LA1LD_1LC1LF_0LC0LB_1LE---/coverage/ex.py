import sys, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, rle, tail_cells, tail_blocks
def fromDW(k, m, tl, maxsteps=10**7):
    # 0^inf D> 0 1 (10)^k 1^m tail
    pad=2000
    cells=[0,1]+[1,0]*k+[1]*m+tail_cells(tl)
    tape=[0]*pad+cells+[0]*3000
    pos,st,lo,hi=pad,3,pad,pad+len(cells)-1
    for i in range(maxsteps):
        t=T[(st,tape[pos])]
        if t is None: return ('halt',i)
        tape[pos]=t[0]; pos+=t[1]; st=t[2]; hi=max(hi,pos)
        if pos<lo:
            lo=pos
            if st==5:
                r=rle(tape[lo:hi+1])
                if r[0]==(0,1) and r[1][0]==1:
                    rest=tape[lo+1+r[1][1]:hi+1]
                    while rest and rest[-1]==0: rest.pop()
                    return (r[1][1]-2*k, tail_blocks(rest), i+1)
    return ('?',)
if __name__=='__main__':
    k=int(sys.argv[1]) if len(sys.argv)>1 else 20
    for j in range(3):
      for L in range(0,4):
        for w in itertools.product((1,2),repeat=L):
          for x in ('end',0,3,4,5):
            tl=[1]*j+[2,0 if False else None]
            tl=[1]*j+[2]+list(w)+([] if x=='end' else [x])+([7] if x==0 else [])
            if L==0 and x not in (0,): continue
            print(j, w, x, fromDW(k,2,tl))
