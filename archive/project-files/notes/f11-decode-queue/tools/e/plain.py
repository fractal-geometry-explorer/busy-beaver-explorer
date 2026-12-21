# segments of plain steps in the exact sweep-map run: length, left-end e before/after
import sys, collections
import sweepmap as S
class E3(S.Engine):
    def run2(self, maxsteps):
        T,t=self.T,self.tape; seg=0; segs=collections.Counter(); maxseg=0; nseg=0; total=0
        while self.steps<maxsteps:
            if self.st==self.rt and t[self.p]==0 and self._jump():
                if seg: segs[min(seg.bit_length(),40)]+=1; maxseg=max(maxseg,seg); nseg+=1; total+=seg; seg=0
                continue
            tr=T[(self.st,t[self.p])]
            if tr is None: return 'halt'
            w,d,self.st=tr; t[self.p]=w; self.p+=d; self.steps+=1; seg+=1
            if self.p<self.lo: self.lo=self.p
            if self.p>self.hi: self.hi=self.p
        print('segments',nseg,'plain steps',total,'longest',maxseg)
        for b in sorted(segs): print('  <2^%d: %d'%(b,segs[b]))
e=E3(sys.argv[1]); e.run2(float(sys.argv[2]))
print('steps',e.steps,'jumps',e.jumps)
