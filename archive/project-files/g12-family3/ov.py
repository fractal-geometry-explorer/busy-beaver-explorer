from tr import *
import sys
def find_overflow(i,maxev=200):
  j,tp=load(i); B=j['B']
  for e in range(maxev):
    end=max(c for c,v in tp.items() if v=='1')
    t0=dict(tp); log=[]
    r=run(tp,B,'D',B,1,log=log)
    if r[0]!='EV': return None
    mx=max(x[0] for x in log)
    if mx>end: return j,B,e,t0,tp,log,end
  return None
if __name__=='__main__':
  for i in range(len(J)):
    r=find_overflow(i,int(sys.argv[1]) if len(sys.argv)>1 else 60)
    if r:
      j,B,e,t0,tp,log,end=r
      # last far-right point, then where the leftward walk breaks
      k=max(range(len(log)),key=lambda k:log[k][0])
      w=k+1
      while w<len(log) and (log[w][1],log[w][2]) in (('D','0'),('A','1'),('E','1'),('B','1')): w+=1
      print(i,'n',j['n'],'ev',e,'end-B',end-B,'walk stops at',log[w][0]-B,log[w][1],log[w][2],'steps',len(log))
