from lang import *
CW=['0110','0010','1100']
J=['011','001','010','000','110']
def build(m=12):
  nf=N()
  C=lambda: star(nf,words(nf,CW))
  CJC=lambda: cat(nf,[C(),opt(nf,cat(nf,[words(nf,J),C()]))])
  forms=[cat(nf,[lit(nf,'0110'*m+'0011'),C()]),
         cat(nf,[lit(nf,'00010'+'0110'*(m-1)+'0011'),C()]),
         cat(nf,[lit(nf,'001110'+'0110'*(m-1)+'0011'),C()]),
         cat(nf,[lit(nf,'110'+'1100'*(m-1)),CJC()])]
  top=cat(nf,[star(nf,lit(nf,'00110')),alt(nf,forms)])
  allf=alt(nf,[top,CJC()])
  a,b=cat(nf,[allf,star(nf,lit(nf,'0'))])
  return dfa(nf,a,b)
