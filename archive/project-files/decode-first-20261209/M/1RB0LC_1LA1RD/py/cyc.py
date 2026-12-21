from sim import T
import random
GL='10111110111110101010101010111011'
def t(j): return '01'*(3*j+2)+'0'
def X(a,M,b):
    left=GL; right=t(0)*3+t(1)*a+''.join(t(j) for j in M)+t(1)*b+t(0)
    return left,right
def run_cycle(a,M,b,maxsteps=10**7):
    left,right=X(a,M,b)
    pad=500
    tape=[0]*pad+[int(c) for c in left+right]+[0]*pad
    h=pad+len(left); s=0
    target=X(a-1,M,b+3)
    tl,tr=target
    n=0; lo=h
    while n<maxsteps:
        bb=tape[h]; tr_=T[(s,bb)]
        if tr_ is None: return ('HALT',n)
        w,d,s=tr_; tape[h]=w; h+=d; n+=1; lo=min(lo,h)
        if h<5 or h>len(tape)-5: return ('EDGE',n)
        if s==0 and n>50:
            st=''.join(map(str,tape)); i=st.find('1'); j=st.rfind('1')
            if st[i:h]==tl and st[h:j+1]==tr.rstrip('0') : return ('OK',n,h-pad)
    return ('TIMEOUT',n)
print(run_cycle(4,[0,0,0,2,0,0,0],5))
random.seed(1)
bad=[]
for a in range(1,5):
  for b in range(0,5):
    for trial in range(6):
      M=[random.choice([0,0,1,1,2,3,4]) for _ in range(random.randint(0,6))]
      r=run_cycle(a,M,b)
      if r[0]!='OK': bad.append((a,b,M,r))
print(len(bad)); print(bad[:20])
