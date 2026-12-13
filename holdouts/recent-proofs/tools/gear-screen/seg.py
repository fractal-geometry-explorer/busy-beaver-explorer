import sys
def parse(tm):
  T={}
  for i,g in enumerate(tm.split('_')):
    for b in (0,1):
      t=g[3*b:3*b+3]
      T[(chr(65+i),b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1),t[2])
  return T
def visit(T,w,qi,pre,qo,post):
  c=list(pre)+list(w); h=len(pre); s=qi; k=0; end=len(c); pl=len(pre)
  for _ in range(5000):
    if h==end:
      if s!=qi or c[end-pl:end]!=list(pre): return None
      c[end-pl:end]=list(post); k+=1; h=end-pl-1; s=qo; continue
    if h<0:
      if s!=qo or c[:pl]!=list(post): return None
      return ''.join(map(str,c[pl:])),k
    tr=T[(s,c[h])]
    if tr is None: return None
    c[h]=tr[0]; h+=tr[1]; s=tr[2]
  return None
if __name__=='__main__':
  tm,qi,pre,qo,post=sys.argv[1:6]
  T=parse(tm); P=lambda x:[int(ch) for ch in x]
  for w in sys.argv[6:]:
    print(w, visit(T,P(w),qi,P(pre),qo,P(post)))
