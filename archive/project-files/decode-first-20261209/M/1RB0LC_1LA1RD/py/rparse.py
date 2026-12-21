import sys,re
tok=re.compile(r'((?:01)*)01111')
def parse(s):
    # find longest run of tokens: scan from left: prefix = minimal such that rest tokenizes greedily as far as possible
    best=None
    for start in range(0,min(40,len(s))):
        i=start; ks=[]
        while True:
            m=tok.match(s,i)
            if not m: break
            ks.append(len(m.group(1))//2+2); i=m.end()
        if best is None or i-start>best[2]-best[1]:
            best=(ks,start,i)
        if len(s)-i<40: break
    ks,a,b=best
    return s[:a],ks,s[b:]
def rle(ks):
    out=[];i=0
    while i<len(ks):
        j=i
        while j<len(ks) and ks[j]==ks[i]: j+=1
        out.append(str(ks[i]) if j-i==1 else '%d^%d'%(ks[i],j-i)); i=j
    return ' '.join(out)
if __name__=='__main__':
    for line in sys.stdin:
        st,cn,S,lo,tape=line.split()
        p,ks,sfx=parse(tape)
        print(st,cn,lo,'L['+p+']',rle(ks),'R['+sfx+']')
