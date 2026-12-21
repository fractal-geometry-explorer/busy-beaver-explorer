import sys,re
def rle(out):
    r=[];j=0
    while j<len(out):
        k=j
        while k<len(out) and out[k]==out[j]: k+=1
        r.append(out[j]+(('^%d'%(k-j)) if k-j>1 else '')); j=k
    return ' '.join(r)
def tokR(s, pats=(('b','0001'),('a','001'))):
    out=[];i=0
    while i<len(s):
        for n,p in pats:
            if s.startswith(p,i): out.append(n); i+=len(p); break
        else: out.append(s[i]); i+=1
    return out
def tokL(s, pats=(('d','1110'),('c','110'))):
    # parse from right to left
    out=[];i=len(s)
    while i>0:
        for n,p in pats:
            if s.endswith(p,0,i): out.append(n); i-=len(p); break
        else: i-=1; out.append(s[i])
    return out[::-1]
def show(line,w=0):
    p=line.split()
    if p[0]=='HALT': return line
    L,R=p[3].split('|')
    R=R.rstrip('0')
    return '%s %s  %s  [%s>]  %s'%(p[0],p[1],rle(tokL(L)),p[1],rle(tokR(R)))
if __name__=='__main__':
    for line in sys.stdin: print(show(line))
