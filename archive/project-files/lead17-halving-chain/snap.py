from tok import *
import sys
def ts(t):
    k,v=t
    return f'{k}{v}' if k!='b' else v
def rle(toks):
    out=[];i=0
    while i<len(toks):
        best=(1,1)
        for p in range(1,5):
            k=1
            while toks[i+k*p:i+(k+1)*p]==toks[i:i+p] and i+(k+1)*p<=len(toks): k+=1
            if k>1 and k*p>best[0]*best[1]: best=(p,k)
        p,k=best
        blk=' '.join(toks[i:i+p])
        out.append(f'({blk})^{k}' if k>1 else blk); i+=p*k
    return ' '.join(out)
if __name__=="__main__":
  N=float(sys.argv[1]); M=int(sys.argv[2]); every=float(sys.argv[3])
  s=Sim()
  nxt=N
  while s.steps<N: s.step()
  cnt=0
  while cnt<M:
      s.step()
      if s.mode=='R' and len(s.L)<=int(sys.argv[4]) and s.steps>=nxt:
          nxt=s.steps+every; cnt+=1
          print(s.steps, 'L:', rle([ts(t) for t in s.L]), ' || R:', rle([ts(t) for t in s.R[::-1]]))
