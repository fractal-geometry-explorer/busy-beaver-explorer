import re,sys
# parse C0 lines of m3c.txt: tokens after 'C0'
def parse(l):
    f=l.split(); t=int(f[0]); toks=f[1:]
    toks[0]=toks[0][2:]  # strip 'C0'
    s=' '.join(toks)
    return t,s
def norm(s):
    s=re.sub(r'^ ?(\d+) 0 (\d+) \|',r'\1 ~ \2 |',s)
    s=re.sub(r'^ ?(\d+) T(\d+) ',r'\1 ~ \2 |',s)
    return s
def nums(s): return [int(x) for x in re.findall(r'(?<![x\^(])\b\d+\b',s)]
def shape(s): return re.sub(r'(?<![x\^(])\b\d+\b','#',s)
lo=int(float(sys.argv[1]));hi=int(float(sys.argv[2]))
rows=[parse(l) for l in open('/tmp/m3c.txt') if l.split()[1].startswith('C0')]
rows=[r for r in rows if lo<=r[0]<=hi]
prev=None;start=None;cnt=0
def key(a,b):
    a=norm(a);b=norm(b)
    if shape(a)!=shape(b): return None
    na,nb=nums(a),nums(b); return tuple((y-x) for x,y in zip(na,nb))
out=[]
i=0
while i<len(rows)-2:
    j=i; k=key(rows[i][1],rows[i+2][1]) if i+2<len(rows) else None
    while j+1<len(rows)-1 and k is not None and j+3<len(rows) and key(rows[j+1][1],rows[j+3][1])==k: j+=1
    out.append('%d %4d vis  %s  ->  d=%s'%(rows[i][0],j-i+1,rows[i][1][:90],k))
    i=j+1
print(len(out)); print('\n'.join(out[:int(sys.argv[3]) if len(sys.argv)>3 else 50]))
