import sys, pickle, re, time
sys.path.insert(0,'.')
exec(open('wcheck.py').read().split("widgets=open(wfile)")[0])
from fix import run
def extract(w):
    w=w.rstrip('0')
    cands=[]
    for f in fronts:
        j=0
        while w.startswith('00110',j) and not w.startswith(f,j): j+=5
        if w.startswith(f,j): cands.append(w[j+len(f):])
    cands.append(w)
    r=min(cands,key=len)
    toks=zparse(r)[1]
    if not toks or not toks[0].startswith('<'): toks=['<>']+toks
    idx=[j for j,c in enumerate(toks) if c not in 'Doi' and j>0]
    if not idx: return None
    lo,hi=idx[0],idx[-1]
    c=''.join(toks[max(1,lo-1):hi+2])
    c=re.sub(r'(D|o|i)\1+', lambda m: m.group(1)+'+', c)
    if hi+2>=len(toks): c+='$'
    if lo==1: c='^'+c
    return c
widgets=open(wfile).read().split()
log=open('wcegis.log','a')
for it in range(int(sys.argv[3])):
    L=SufLang(*build(widgets)); t=time.time()
    res=run(L,top)
    if res[0]!='EMPTY':
        print(it,res[0],res[1:4],file=log,flush=True); break
    w=res[2]; c=extract(w)
    print(it,'%.1fs'%(time.time()-t),'witness',''.join(zparse(w)[1])[:80],'->',c,file=log,flush=True)
    if c is None or c in widgets: print('cannot extract / repeat',file=log,flush=True); break
    widgets.append(c)
    open('w_cur.txt','w').write(' '.join(widgets))
