"""Visit tree: reads of unknown cells branch, B entering the first unknown cell is a nested visit."""
import sys
def table(T):
  tr={}
  for i,r in enumerate(T.split('_')):
    for b in range(2):
      s=r[3*b:3*b+3]
      tr[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
  return tr
def build(tr,MAXC=20,MAXS=4000):
  nodes=[]  # each: ('read',c0,c1) | ('call',ch) | ('exit',cells) | ('bad',why)
  def new(x): nodes.append(x); return len(nodes)-1
  def go(cells,p,st,steps):
    while True:
      if p==-1:
        return new(('exit',tuple(cells))) if st==2 else new(('bad','exitstate'))
      if steps>MAXS: return new(('bad','steps'))
      if p==len(cells):
        if len(cells)>=MAXC: return new(('bad','cells'))
        idx=new(None)
        a=go(cells+[0],p,st,steps); b=go(cells+[1],p,st,steps)
        nodes[idx]=('read',a,b); return idx
      x=tr[(st,cells[p])]
      if x is None: return new(('bad','halt'))
      w,d,ns=x; cells=cells[:]; cells[p]=w; steps+=1
      if d==1 and ns==1 and p+1==len(cells):
        idx=new(None); ch=go(cells,p,2,steps); nodes[idx]=('call',ch); return idx
      p+=d; st=ns
  root=go([],0,1,0)
  return nodes,root
if __name__=='__main__':
  tr=table(sys.argv[1] if len(sys.argv)>1 else "1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE")
  for MC in (8,10,12,14,16,20):
    nodes,root=build(tr,MC)
    import collections
    print(MC,len(nodes),collections.Counter(n[0] if n[0]!='bad' else 'bad:'+n[1] for n in nodes))
