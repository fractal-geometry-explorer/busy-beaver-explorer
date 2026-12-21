from lang import *
from build4 import mk,union
CW=['0110','0010','1100']
PRE=['','11','110','011','000','001','010','01','0','0011']
JJ=['0','01','010','011','000','001','0011']
def nested(nd=2,pre=PRE,jj=JJ):
  def f(nf):
    C=lambda: star(nf,words(nf,CW))
    parts=[alt(nf,[lit(nf,p) if p else lit(nf,'') for p in pre]),C()]
    for i in range(nd): parts.append(opt(nf,cat(nf,[words(nf,jj),C()])))
    return cat(nf,parts)
  return f
def top(m=12):
  def f(nf):
    C=lambda: star(nf,words(nf,CW))
    forms=[cat(nf,[lit(nf,'0110'*m+'0011'),C()]),
         cat(nf,[lit(nf,'00010'+'0110'*(m-1)+'0011'),C()]),
         cat(nf,[lit(nf,'001110'+'0110'*(m-1)+'0011'),C()]),
         cat(nf,[lit(nf,'110'+'1100'*(m-1)),nested()(nf)])]
    return cat(nf,[star(nf,lit(nf,'00110')),alt(nf,forms)])
  return f
def build(): return union(mk(top()),mk(nested()))
