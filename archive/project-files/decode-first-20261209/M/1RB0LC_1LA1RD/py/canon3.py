import sys
from trip import load
from sim import T
def toks(tape,i):
    out=[]
    while True:
        k=0; j=i
        while tape[j]==0 and tape[j+1]==1: k+=1; j+=2
        if k==0 or tape[j]!=0: return out,i
        out.append(k); i=j+1
def rle(ks):
    out=[];i=0
    while i<len(ks):
        j=i
        while j<len(ks) and ks[j]==ks[i]: j+=1
        out.append(str(ks[i]) if j-i==1 else '%d^%d'%(ks[i],j-i)); i=j
    return ' '.join(out)
def canon(step,ncyc,leftword=None,show=True):
    h,s,tape=load(step)
    pad=300
    tape=[0]*pad+tape+[0]*30000; h+=pad; n=step
    last=None; cnt=0; res=[]
    while cnt<ncyc:
        b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
        if s==0 and tape[h-3:h]==[0,1,1]:
            tk,e=toks(tape,h)
            if tk and (last is None or n-last>500):
                lft=''.join(map(str,tape[:h])); i=lft.find('1')
                tail=''.join(map(str,tape[e:])).rstrip('0')
                res.append((n,lft[i:],tk,tail)); cnt+=1
                if show: print(n,lft[i:],'|',rle(tk),'|',tail)
            last=n
    return res
if __name__=='__main__':
    canon(int(sys.argv[1]),int(sys.argv[2]))
