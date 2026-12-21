"""Prototype of the Coq simulator: leansim's algorithm plus three level macros.
L: D, moving left, front = 1 0 (011)^(m+1) 1 ...  -> front = 1 ..., back gets (100)^m 1 0 1 1 0   (5+3m steps)
R: C, moving right, front = (100)^m 1 0 1 1 0 ...  -> back gets 1 1 (011)^(m+1)                 (5+3m steps)
E: C, moving right, front = (100)^m 1 0 0 1 (end)  -> back gets 0 (011)^(m+1), state A           (4+3m steps)
At every visit the left side is put in canonical form (as for the jump)."""
import sys,os,time,collections
H='/home/user/busy-beaver-explorer/holdouts/1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE/py'
sys.path.insert(0,H); sys.path.insert(0,H+'/../../../tools/py')
from leansim import Sim,Halt,W
X=(1,0,0)
class MSim(Sim):
    def __init__(s):
        super().__init__(); s.nL=s.nR=s.nE=0; s.ngen=0
    def macro(s):
        f=s.front
        if not s.dirR and s.st==3:   # D
            # nearest last
            if len(f)>=4 and f[-1]==1 and f[-2]==0 and isinstance(f[-3],list) and f[-3][0]==W and f[-4]==1:
                k=f[-3][1]; m=k-1
                del f[-3:]   # keep f[-4] (the 1) as the new head cell... f[-1] was head 1, f[-2]=0, f[-3]=run
                # f now ends with the 1 (old f[-4]) -> head cell
                b=s.back
                for x in (0,1,1,0,1): b.append(x)   # nearest first is 1 0 1 1 0 -> push in reverse
                if m>0: b.append([X,m])
                s.steps+=5+3*m; s.nL+=1; return True
            return False
        if s.dirR and s.st==2:       # C
            i=len(f)-1; m=0
            if i>=0 and isinstance(f[i],list):
                if f[i][0]!=X: return False
                m=f[i][1]; i-=1
            if i>=4 and f[i]==1 and f[i-1]==0 and f[i-2]==1 and f[i-3]==1 and f[i-4]==0:
                del f[i-4:]
                s.pushRun(s.back,W,m+1); s.back.append(1); s.back.append(1)
                s.steps+=5+3*m; s.nR+=1; return True
            if i==3 and f[3]==1 and f[2]==0 and f[1]==0 and f[0]==1:
                del f[:]
                s.pushRun(s.back,W,m+1); s.back.append(0); s.st=0
                s.steps+=4+3*m; s.nE+=1; return True
        return False
    def run(s,tlimit=1e9):
        t0=time.time(); n=0
        try:
            while True:
                n+=1
                if s.dirR and not s.front and s.st==0:
                    s.nvisit+=1
                    if not s.try_jump(): s.back=s.canon()
                if s.macro(): continue
                s.ngen+=1; s.step()
        except Halt:
            s.rounds=n; return True
if __name__=='__main__':
    t=time.time(); s=MSim(); h=s.run()
    print('HALT' if h else 'no', 'steps',s.steps)
    print('rounds',s.rounds,'generic',s.ngen,'L',s.nL,'R',s.nR,'E',s.nE,'visits',s.nvisit,'jumps',s.njump,'time %.0f'%(time.time()-t))
