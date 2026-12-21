L=['01110','1110','000','010']
def parse(w):
  out=[];i=0
  while i<len(w):
    for l in L:
      if w.startswith(l,i): out.append(l);i+=len(l);break
    else: out.append('|'+w[i:]);break
  return out
