import sys
from collections import defaultdict
FIRST=[26,13,9,6]
def run(N, ds=FIRST):
    arr=defaultdict(list)  # level -> list of (cycle, kind, value, d_before)
    ds=list(ds)
    for cyc in range(N):
        a=ds[0]+61; i=0
        while True:
            if i+1<len(ds): y=ds[i+1]
            else: y=0
            arr[i].append((cyc,'W',a))
            if i+1>=len(ds) and a==1: return arr,None
            if a%2:
                ds[i]=a//2+1
                if i+1>=len(ds): ds.append(0)
                a=y+a//2; i+=1
            else:
                ds[i]=a//2+3
                if i+1>=len(ds): ds.append(a//2)
                else: ds[i+1]=y+a//2
                break
    return arr,ds
if __name__=="__main__":
  arr,ds=run(int(sys.argv[1]))
  print(ds)
