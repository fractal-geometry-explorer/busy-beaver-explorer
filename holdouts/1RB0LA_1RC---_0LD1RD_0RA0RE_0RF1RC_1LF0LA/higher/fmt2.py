import sys,re,math
def isG(g,j): return g==2*4**j-2
def gapfmt(g):
    if g<100: return str(g)
    k=round(math.log(g/2,4)); base=2*4**k-2; d=g-base
    if abs(d) < base/4: return f"G{k}{'+' if d>=0 else ''}{d}" if d else f"G{k}"
    return f"~4^{math.log(g,4):.2f}"
def parse(line):
    R=line.split('R:')[1].split()
    return [(int(t[0]),int(t[2:])) for t in R if '^' in t]
def tokens(runs):
    # tokens: ('g',n) gap, ('M',) mark 1^6, ('E',) end, ('X',c) other ones
    out=[];i=0
    while i<len(runs):
        if runs[i:i+4]==[(0,6),(1,12),(0,2),(1,4)]: out.append(('E',));i+=4;continue
        s,c=runs[i]
        out.append(('g',c) if s==0 else (('M',) if c==6 else ('X',c)));i+=1
    return out
def compress(t):
    # find staircases: M g(G_j) M g(G_{j-1}) ... M g(30) M? ... E
    s=[];i=0
    while i<len(t):
        # try staircase starting at i: ('g',G_j) followed by M ... ending E
        if t[i][0]=='g':
            g=t[i][1]; j=None
            for jj in range(2,200):
                if isG(g,jj): j=jj;break
            if j is not None:
                k=i;jj=j;ok=True
                while jj>=2:
                    if k+1<len(t) and t[k][0]=='g' and isG(t[k][1],jj) and t[k+1]==('M',): k+=2;jj-=1
                    else: ok=False;break
                if ok and k<len(t) and t[k]==('E',):
                    s.append(f"S{j}");i=k+1;continue
        a=t[i]
        s.append(gapfmt(a[1]) if a[0]=='g' else ('|' if a[0]=='M' else ('E' if a[0]=='E' else f"[1^{a[1]}]")))
        i+=1
    return ' '.join(s)
if __name__=='__main__':
    for line in sys.stdin:
        if line.startswith('RESTART'):
            print(line.split()[1], compress(tokens(parse(line)))[:int(sys.argv[1]) if len(sys.argv)>1 else 300])
