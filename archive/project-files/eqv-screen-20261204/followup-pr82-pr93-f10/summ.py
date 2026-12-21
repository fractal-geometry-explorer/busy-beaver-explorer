import re,sys
sys.argv=[sys.argv[0],sys.argv[1],'0']+sys.argv[2:]
import importlib.util
spec=importlib.util.spec_from_file_location('p93',"/home/user/eqv/p93/parse93.py"); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
txt=open(sys.argv[1]).read()
def short(x):
    s=str(x); return s if len(s)<12 else '%se%d'%(s[:3],len(s)-1)
for b in re.split(r'(?=\("J\d+")',txt):
    mm=re.match(r'\("J(\d+)"',b)
    if not mm: continue
    p=m.P(m.tok(b))
    while p.pk()!='Some': p.nx()
    p.nx()
    try: l,r,mode,L,f=m.parse_state(p)
    except Exception as e: print('J',mm.group(1),'incomplete',e); continue
    def ws(w):
        k,v=w
        if k in('raw','DEF','w'): return ''.join(map(str,v)) if len(v)<20 else '%s[%d]'%(k,len(v))
        return k+str(len(v))
    print('J'+mm.group(1),mode)
    print('  L:',' '.join('%s^%s'%(ws(w),short(n)) for w,n in L))
    print('  r_raw:',' '.join('%s^%s'%(ws(w),short(n)) for w,n in f['r_raw']))
    print('  d_front(%d):'%len(f['d_front']),' '.join('D%s^%s'%(a,short(b)) for a,b in f['d_front'][:12]),'...',' '.join('D%s^%s'%(a,short(b)) for a,b in f['d_front'][-4:]))
    print('  d_back:',' '.join('D%s^%s'%(a,short(b)) for a,b in f['d_back']))
    print('  r_tail:',' '.join('%s^%s'%(ws(w),short(n)) for w,n in f['r_tail']))
