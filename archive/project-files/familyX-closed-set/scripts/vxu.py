# Unbatched visit engine: every visit is one call; hook(i) is called at every visit start.
import sys
sys.setrecursionlimit(1000000)
import vxrec as vx
class VXU(vx.VX):
    hook=None
    def V1(self, i):
        t=self.t
        if len(t)<i+8: t.extend([0]*(i+8-len(t)))
        if self.hook: self.hook(i)
        self.visits+=1
        a,b,c,d=t[i],t[i+1],t[i+2],t[i+3]
        if a==1:
            if b==1 and c==0 and d==0: self.steps+=self.c4; self.V1(i+4); self.V1(i+4); return
            if t[i:i+7]==[1,1,0,1,1,0,0]:
                self.steps+=self.c7; self.V1(i+7); t[i:i+7]=[1,1,0,0,1,1,0]; self.V1(i+4); return
            raise vx.Halt('window %s at %d'%(''.join(map(str,t[i:i+12])),i))
        if b==1: t[i]=0; t[i+1]=0; self.steps+=self.c1; return
        if c==0: t[i:i+3]=[0,1,1]; self.steps+=self.c2; return
        if d==0: t[i:i+4]=[0,1,1,0]; self.steps+=self.c3; self.V1(i+4); return
        if t[i:i+5]==[0,0,1,1,0]: t[i:i+5]=[0,1,1,0,0]; self.steps+=self.c5; self.V1(i+5); return
        if t[i:i+7]==[0,0,1,1,1,0,0]: t[i:i+7]=[0,1,1,0,1,1,0]; self.steps+=self.c6; self.V1(i+7); return
        raise vx.Halt('window %s at %d'%(''.join(map(str,t[i:i+12])),i))
    def round(self):
        self.V1(0); self.t.insert(0,0); self.steps+=self.cend; self.round_no+=1
        while self.t and self.t[-1]==0: self.t.pop()
if __name__=='__main__':
    import time
    a=vx.VX(vx.M1); a.start(); b=VXU(vx.M1); b.start()
    t0=time.time()
    while a.round_no<int(sys.argv[1]):
        a.round(); b.round()
        assert a.t==b.t and a.steps==b.steps, a.round_no
    print('ok', a.round_no, a.steps, b.visits, '%.1fs'%(time.time()-t0))
