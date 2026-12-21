"""Visit trees for several entry states (kinds). A visit of kind X: state X enters a fresh cell from the left;
it ends when the head first steps left of that cell, in state C.  Entering a fresh cell in a kind state is a call."""
from tree import table
def build(tr,kinds=(1,0),MAXC=20,MAXS=4000):
  nodes=[]
  def new(x): nodes.append(x); return len(nodes)-1
  def go(cells,p,st,steps):
    while True:
      if p==-1: return new(('exit',tuple(cells))) if st==2 else new(('bad','exitstate'))
      if steps>MAXS: return new(('bad','steps'))
      if p==len(cells):
        if len(cells)>=MAXC: return new(('bad','cells'))
        idx=new(None); a=go(cells+[0],p,st,steps); b=go(cells+[1],p,st,steps); nodes[idx]=('read',a,b); return idx
      x=tr[(st,cells[p])]
      if x is None: return new(('bad','halt'))
      w,d,ns=x; cells=cells[:]; cells[p]=w; steps+=1
      if d==1 and ns in kinds and p+1==len(cells):
        idx=new(None); ch=go(cells,p,2,steps); nodes[idx]=('call',ns,ch); return idx
      p+=d; st=ns
  roots={k:go([],0,k,0) for k in kinds}
  return nodes,roots
if __name__=='__main__':
  import collections
  tr=table("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE")
  for MC in (10,14,20):
    nodes,roots=build(tr,MAXC=MC)
    print(MC,len(nodes),roots,collections.Counter(n[0] if n[0]!='bad' else 'bad:'+n[1] for n in nodes))
