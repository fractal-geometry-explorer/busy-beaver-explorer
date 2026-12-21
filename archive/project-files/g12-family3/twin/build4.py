from lang import *
CW=['0110','0010','1100']
J=['011','001','010','000','110']
def mk(fn):
  nf=N();a,b=fn(nf);a2,b2=cat(nf,[(a,b),star(nf,lit(nf,'0'))]);return dfa(nf,a2,b2)
def union(*das):
  D=[];A=set();off=0
  for d,a in das:
    D+= [[x+off for x in row] for row in d];A|={x+off for x in a};off+=len(d)
  return D,A
def build(m=12):
  C=lambda nf: star(nf,words(nf,CW))
  CJC=lambda nf: cat(nf,[C(nf),opt(nf,cat(nf,[words(nf,J),C(nf)]))])
  def top(nf):
    forms=[cat(nf,[lit(nf,'0110'*m+'0011'),C(nf)]),
         cat(nf,[lit(nf,'00010'+'0110'*(m-1)+'0011'),C(nf)]),
         cat(nf,[lit(nf,'001110'+'0110'*(m-1)+'0011'),C(nf)]),
         cat(nf,[lit(nf,'110'+'1100'*(m-1)),CJC(nf)])]
    return cat(nf,[star(nf,lit(nf,'00110')),alt(nf,forms)])
  return union(mk(top),mk(CJC))
