"""tok.py: read lines 'step pos bits' (from c/lsim) and print the tape as words: k means 1^k 0, k^m is m copies,
0s beyond one are written as 0^j."""
import sys, re
def toks(bits):
    out=[]
    for m in re.finditer(r'(1*)(0*)', bits):
        o,z=len(m.group(1)),len(m.group(2))
        if o==0 and z==0: continue
        if z==0: out.append(('1',o,'')); continue
        out.append(('w',o,1))
        for _ in range(z-1): out.append(('w',0,1))
    # group
    g=[]
    for t in out:
        if g and g[-1][0]==t[:2]: g[-1][1]+=1
        else: g.append([t[:2],1])
    s=[]
    for (k,o),m in g:
        if k=='1': s.append(f"1^{o}")
        else: s.append(str(o) if m==1 else f"{o}^{m}")
    return ' '.join(s)
if __name__=='__main__':
    for line in sys.stdin:
        p=line.split()
        if len(p)<3: print(line.strip()); continue
        print(p[0], toks(p[2]))
