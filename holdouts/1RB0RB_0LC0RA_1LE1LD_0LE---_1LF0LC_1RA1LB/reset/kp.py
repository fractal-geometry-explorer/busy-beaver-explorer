import re
def expand(s): return re.sub(r'\s*a(\d+)\s*',lambda m:'10'*int(m.group(1)),s).replace(' ','')
def kparse(L,R,top='100'):
    if not L.startswith(top): return None
    m=re.fullmatch(r'((?:(?:10)*(?:1000|1100|0100))*)((?:10)*)',L[len(top):])
    if not m: return None
    ds=[(len(g[0])//2,{'1000':0,'1100':1,'0100':2}[g[1]]) for g in re.findall(r'((?:10)*)(1000|1100|0100)',m.group(1))]
    R=R.rstrip('0')
    if R=='' : return None
    my=re.fullmatch(r'001((?:01)*)',R)
    if not my: return None
    return ds,len(m.group(2))//2,len(my.group(1))//2+1
def inc(ds):
    ds=list(ds); i=len(ds)-1
    while i>=0 and ds[i][1]==2: ds[i]=(ds[i][0],0); i-=1
    if i<0: return [(0,0)]+ds
    ds[i]=(ds[i][0],ds[i][1]+1); return ds
def lines(fn=None):
    import sys; fn = fn or sys.argv[2]
    for l in open(fn):
        a,b=l.split(': ',1); n=int(a.split()[0]); x=int(a.split('x=')[1])
        L,R=b.rstrip('\n').split('|'); yield n,x,expand(L),expand(R)
