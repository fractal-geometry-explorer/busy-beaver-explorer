import subprocess,sys
from parseT import parseT
from tok import tk
def R(ms): return "".join("00"+"10"*m for m in ms)+"001"
def X(i,ms): return "00010"+"10"*i+R(ms)
def Y(i,ms): return "00010110"+"10"*i+R(ms)
def go(r,ds,T,n,show=True):
    out=subprocess.run(["./nest",str(r),ds,T,str(n),"1"],capture_output=True,text=True).stdout.split("\n")
    res=[]
    for line in out:
        if not line.startswith("E"):
            if line: print(line)
            continue
        _,nn,rr,dd,TT=line.split()
        p=parseT(TT)
        if show: print(nn,rr,dd[:50],"|",p if p else "UNPARSED "+tk(TT)[:200])
        res.append((rr,dd,TT,p))
    return res
if __name__=="__main__":
    T=eval(sys.argv[3])
    go(int(sys.argv[1]),sys.argv[2],T,int(sys.argv[4]))
