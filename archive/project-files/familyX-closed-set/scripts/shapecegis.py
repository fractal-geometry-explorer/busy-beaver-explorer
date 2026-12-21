import sys,re,time
sys.path.insert(0,'.')
from rlang import RLang
from fix import run
from zparse import zparse
def shape(toks):
    j=len(toks)
    while j>0 and toks[j-1] in 'Doi': j-=1
    s=''.join(toks[:j])
    s=re.sub(r'(oZ){2,}','(oZ)+',s)
    s=re.sub(r'([Doi])\1+',r'\1+',s)
    return s
fronts=set(l.split()[1].split('|')[0] for l in open(sys.argv[1]).read().split('\n')[1:] if l.strip())
body=sys.argv[3] if len(sys.argv)>3 else '(D|o|i)*(<11>|<011>|<001>)?'
for it in range(int(sys.argv[2])):
    rx='('+'|'.join(f if f else '<>' for f in sorted(fronts))+')'+body
    L=RLang(rx); t=time.time()
    res=run(L,'0011100')
    if res[0]!='EMPTY':
        print(res[0],res[1:4] if res[0]=='BAD' else res[1:], len(fronts)); break
    w=res[2]
    c,toks=zparse(w); s=shape(toks)
    print(it,'%.1fs'%(time.time()-t),'add',s,'  from',w[:60],flush=True)
    if s in fronts: print('already there?!'); break
    fronts.add(s)
open('fronts_out.txt','w').write('\n'.join(sorted(fronts)))
