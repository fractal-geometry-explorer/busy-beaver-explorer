from ov import *
def at_stop(i):
  j,B,e,t0,tp,log,end=find_overflow(i)
  k=max(range(len(log)),key=lambda k:log[k][0]); w=k+1
  while (log[w][1],log[w][2]) in (('D','0'),('A','1'),('E','1'),('B','1')): w+=1
  # reconstruct tape at step w: replay from t0
  t=dict(t0); 
  for (h,s,c) in log[:w]:
    t[h]=T[(s,c)][0]
  return j,B,t0,t,tp,log,w
if __name__=='__main__':
  import sys
  for i in map(int,sys.argv[1:]):
    j,B,t0,t,tp,log,w=at_stop(i); h=log[w][0]
    print(i,'n',j['n'],'m',j['m'],'stop',h-B,log[w][1])
    s=pr(t,B-30,h+16); a=pr(tp,B-30,h+16)
    print('   at stop: ',s[:h-B+30]+'('+log[w][1]+')'+s[h-B+30:])
    print('   event end:',a)
