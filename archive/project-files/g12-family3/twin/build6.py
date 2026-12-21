from lang import *
from build4 import mk,union
from build5 import top
CW=['0110','0010','1100']
def shape_lang(sh):
  def f(nf):
    parts=[]
    for ch in sh:
      parts.append(star(nf,words(nf,CW)) if ch=='C' else lit(nf,ch))
    if not parts: parts=[lit(nf,'')]
    return cat(nf,parts)
  return f
def build(shapes):
  comps=[mk(top())]+[mk(shape_lang(s)) for s in shapes]
  return union(*comps)
