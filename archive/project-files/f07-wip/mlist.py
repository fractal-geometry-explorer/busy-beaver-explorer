import sys,re
from tok import rle
# L-form tape string -> m list. tape = '1' '1'? then (01)^m 1 ...
def mlist(s):
    s=s.rstrip('0')
    out=[];i=0;m=0
    # parse greedily: count '01' pairs, then expect '1'
    while i<len(s):
        if s[i]=='0' and i+1<len(s) and s[i+1]=='1': m+=1;i+=2
        elif s[i]=='1': out.append(str(m));m=0;i+=1
        else:
            if m: out.append(f"{m}*"); m=0
            out.append('z'); i+=1
    if m: out.append(f"{m}*")
    return out
if __name__=='__main__':
    for line in sys.stdin:
        p=line.split()
        if len(p)<4: print(line.strip());continue
        print(p[0],p[1],rle(mlist(p[3])))
