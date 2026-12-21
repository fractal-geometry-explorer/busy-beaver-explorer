from lang import *
import sys
CW=['0110','0010','1100']
DEF=sys.argv[1].split(',') if len(sys.argv)>1 else ['0','01','000','010','011','001','110','0011']
nd=int(sys.argv[2]) if len(sys.argv)>2 else 2
def build(withP):
  nf=N()
  parts=[]
  if withP: parts.append(star(nf,lit(nf,'00110')))
  parts.append(star(nf,words(nf,CW)))
  for i in range(nd):
    parts.append(opt(nf,cat(nf,[words(nf,DEF),star(nf,words(nf,CW))])))
  parts.append(star(nf,lit(nf,'0')))
  a,b=cat(nf,parts)
  return dfa(nf,a,b)
