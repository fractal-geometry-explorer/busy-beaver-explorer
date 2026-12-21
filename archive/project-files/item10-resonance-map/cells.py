from cyc import *
def parts(t,start):
    out=[];i=start;k=0;s=start
    last=max(i for i,c in enumerate(t) if c)
    while i<=last+1:
        if t[i]: k+=1
        else:
            if k!=3: out.append((s-start,k))
            k=0; s=i+1
        i+=1
    return out
def trace(bl,cycles,pad=200):
    t,p0=tape_of(bl,pad); p=p0+1
    print(0,parts(t,p-1))
    for c in range(cycles):
        r,n,p=cycle(t,p)
        if not isinstance(r,list): print(r);break
        print(c+1,parts(t,p-1))
if __name__=="__main__":
    D=('D',1)
    trace([4,2]+[D]*3+[1]+[D]*2+[1]+[D]*3+[5]+[D]*4+[1]+[D]*40+[1],16)
