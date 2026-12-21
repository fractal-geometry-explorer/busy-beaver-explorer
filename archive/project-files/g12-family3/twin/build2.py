from lang import *
CW=['0110','0010','1100']
SEQS=[(),('010',),('000',),('01',),('110',),('011',),('001',),('0011',),('0',),('0','0011'),('001','011'),('0','0')]
def build(withP=True,seqs=SEQS):
  nf=N();alts=[]
  for sq in seqs:
    parts=[star(nf,words(nf,CW))]
    for d in sq: parts+= [lit(nf,d),star(nf,words(nf,CW))]
    alts.append(cat(nf,parts))
  body=alt(nf,alts)
  parts=([star(nf,lit(nf,'00110'))] if withP else [])+[body,star(nf,lit(nf,'0'))]
  a,b=cat(nf,parts)
  return dfa(nf,a,b)
