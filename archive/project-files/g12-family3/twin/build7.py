from lang import *
from build4 import mk,union
from build5 import top
from build6 import shape_lang
def build(shapes,jmax=12):
  def N(nf): return alt(nf,[shape_lang(s)(nf) for s in shapes])
  comps=[mk(top())]+[mk(shape_lang(s)) for s in shapes]
  for j in range(1,jmax+1):
    comps.append(mk(lambda nf,j=j: cat(nf,[lit(nf,'1100'*j),N(nf)])))
  comps.append(mk(N))
  return union(*comps)
