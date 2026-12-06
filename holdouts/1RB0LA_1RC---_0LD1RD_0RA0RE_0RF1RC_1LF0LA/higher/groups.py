import sys,math
from fmt2 import parse,tokens,isG
def lg(g): return f"{math.log(g,4):.2f}" if g>0 else "0"
def analyze(t):
    out=[];i=0
    while i<len(t):
        a=t[i]
        if a[0]=='g':
            # staircase?
            g=a[1]; j=None
            for jj in range(2,400):
                if isG(g,jj): j=jj;break
            if j is not None:
                k=i;jj=j;ok=True
                while jj>=2:
                    if k+1<len(t) and t[k][0]=='g' and isG(t[k][1],jj) and t[k+1]==('M',): k+=2;jj-=1
                    else: ok=False;break
                if ok and k<len(t) and t[k]==('E',):
                    out.append(f"S{j}");i=k+1;continue
            out.append(f"g{lg(g)}");i+=1;continue
        if a[0]=='M': i+=1; continue   # marks implicit between gaps
        if a[0]=='E': out.append('E');i+=1;continue
        # remains: count marks of form 0^1 1^6 following
        n=0;k=i
        while k<len(t) and t[k][0]!='g' or (k<len(t) and t[k]==('g',1)) or (k<len(t) and t[k]==('g',2)): k+=1
        out.append(f"REM[{k-i}tok]");i=k
    return out
for line in sys.stdin:
    if line.startswith('RESTART'):
        print(line.split()[1], ' '.join(analyze(tokens(parse(line))))[:int(sys.argv[1]) if len(sys.argv)>1 else 300])
    elif line.startswith('MAX') and 'tp=2' in line: print(line.strip()[:80])
