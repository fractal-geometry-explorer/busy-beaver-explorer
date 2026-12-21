import sys, collections; sys.path.insert(0,'.')
import hybrid, cf, frames, f05_run
class H(hybrid.Hybrid):
    log=[]
    def go(self,l,t0,depth=0):
        r=super().go(l,t0,depth)
        if not cf.clean(tuple(l)):
            self.log.append((depth,tuple(l),r[0],r[1],tuple(r[2])))
        return r
m=sys.argv[1]; N=float(sys.argv[2])
fr,fa,st=frames.info(m)
h=H(fa); h.run("ABCDEF".index(st),N)
c=collections.Counter()
for d,l,e,p,X in h.log:
    key=(e,p,l[:2] if len(l)>1 else l, )
    c[(e,p,tuple(min(x,99) for x in l[:3]))]+=1
for k,v in sorted(c.items(),key=lambda x:-x[1])[:60]: print(v,k)
print(len(h.log), h.halted, len(h.fev))
