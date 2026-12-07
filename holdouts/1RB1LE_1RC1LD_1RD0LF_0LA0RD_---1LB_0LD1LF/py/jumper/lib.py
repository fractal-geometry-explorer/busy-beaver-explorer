import re,subprocess
def expand(toks):
    out=''
    for tk in toks:
        if '^' in tk: a,b=tk.split('^'); out+=a*int(b)
        else: out+=tk
    return out
def epochs(path='fl.txt'):
    res=[]
    for l in open(path):
        p=l.split()
        if len(p)>2 and p[1]=='F>0':
            R=expand(p[2:]); n=len(re.match('1*',R).group()); res.append((int(p[0]),n,R[n:]))
    return res
def run_ep(n,rest,mx=10**12):
    o=subprocess.run(['./ep','0'+'1'*n+rest,str(mx)],capture_output=True,text=True).stdout.split()
    if o[0]!='EP': return o[0],None,None
    st=int(o[1]); res=o[2]; m=len(re.match('01*',res).group())-1
    return st,m,res[m+1:]
def rle(s):
    return ' '.join(f"{c}^{len(g)}" if len(g)>1 else c for g,c in ((m.group(),m.group()[0]) for m in re.finditer(r'0+|1+',s)))
