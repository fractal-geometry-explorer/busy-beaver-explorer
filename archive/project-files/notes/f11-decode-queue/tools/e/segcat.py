import sys, collections
import sweepmap as S
def s01(b): return ''.join('1' if c else '0' for c in b)
class E4(S.Engine):
    def run3(self, maxsteps):
        T,t=self.T,self.tape; inseg=False; cat=collections.Counter(); first={}
        while self.steps<maxsteps:
            if self.st==self.rt and t[self.p]==0 and self._jump():
                if inseg:
                    lo,hi=mn-2,mx+3
                    key=(st0,p0-lo,s01(before[lo-blo:hi-blo]) if False else None)
                    after=s01(t[lo:hi]); bef=s01(snap[lo-slo:hi-slo])
                    k=(st0,p0-lo,bef,after,self.p-lo)
                    cat[k]+=1; first.setdefault(k,self.steps); inseg=False
                continue
            if not inseg:
                inseg=True; st0=self.st; p0=self.p; mn=mx=self.p
                slo=self.lo-5; snap=bytes(t[slo:self.hi+10])
            tr=T[(self.st,t[self.p])]
            if tr is None: return 'halt'
            w,d,self.st=tr; t[self.p]=w; self.p+=d; self.steps+=1
            mn=min(mn,self.p); mx=max(mx,self.p)
            if self.p<self.lo: self.lo=self.p
            if self.p>self.hi: self.hi=self.p
        return cat,first
e=E4(sys.argv[1]); cat,first=e.run3(float(sys.argv[2]))
print('segments',sum(cat.values()),'distinct',len(cat))
lens=collections.Counter(len(k[2]) for k in cat)
print('touched widths (distinct kinds):',sorted(lens.items())[:20], '... max',max(lens))
import pickle; pickle.dump((cat,first),open('segcat.pkl','wb'))
