import sys,re
def canon(t):
    t=t.strip('0'); out=[];i=0
    while i<len(t):
        if t.startswith('0001',i) or t.startswith('1110',i): out.append('b'); i+=4
        elif t.startswith('001',i) or t.startswith('110',i): out.append('a'); i+=3
        else: out.append(t[i]); i+=1
    return out
def rle(L):
    r=[];prev=None;c=0
    for x in L:
        if x==prev:c+=1
        else:
            if prev is not None: r.append(prev+('^%d'%c if c>1 else ''))
            prev=x;c=1
    if prev is not None: r.append(prev+('^%d'%c if c>1 else ''))
    return r
if __name__=="__main__":
    prev=None
    for line in sys.stdin:
        p=line.split(); T=rle(canon(p[-1]))
        if prev is None: print(p[0],' '.join(T)); prev=T; continue
        i=0
        while i<min(len(T),len(prev)) and T[i]==prev[i]: i+=1
        j=0
        while j<min(len(T),len(prev))-i and T[-1-j]==prev[-1-j]: j+=1
        print(p[0],p[1],'pre=%d suf=%d'%(i,j),' '.join(prev[max(0,i-1):len(prev)-j+1]),' ==> ',' '.join(T[max(0,i-1):len(T)-j+1]))
        prev=T
    