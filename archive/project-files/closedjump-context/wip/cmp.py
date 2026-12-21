import sys, random, signal, json
sys.path.insert(0,'.')
import cj, cjk, verify_cjk
from multiprocessing import Pool
def one(i):
    rng = random.Random(1000+i)
    ns = rng.choice((3,4,5))
    rows=[]
    for s in range(ns):
        rows.append(''.join(rng.choice('01')+rng.choice('LR')+rng.choice('ABCDE'[:ns]) for _ in range(2)))
    rows[0]='1RB'+rows[0][3:]
    q=rng.randrange(1,ns); b=rng.randrange(2)
    rows[q]=rows[q][:3*b]+'---'+rows[q][3*b+3:]
    m='_'.join(rows)
    T=cj.parse(m)
    if cj.direct(T,{},0,0,100000)[3]: return None
    def al(*_): raise TimeoutError
    signal.signal(signal.SIGALRM, al)
    out=[m]
    for f in (lambda: cj.search(m,checkpoints=(1000,10000)), lambda: cjk.search(m,6,checkpoints=(1000,10000))):
        signal.alarm(20)
        try: c=f()
        except TimeoutError: c='to'
        except Exception as e: c='err '+repr(e)
        signal.alarm(0)
        out.append(c if not isinstance(c,dict) else ('C', max([c.get('k',0)]+[L.get('k',0) for s in 'LR' for L in c[s]['levels']])))
        if isinstance(c,dict) and 'k' in c:
            try: verify_cjk.check(c)
            except Exception as e: print('BAD', m, e, flush=True); return ['BAD',m]
    return out
with Pool(4) as p:
    res=[r for r in p.imap_unordered(one, range(int(sys.argv[1]))) if r]
a=sum(isinstance(r[1],tuple) for r in res); b=sum(isinstance(r[2],tuple) for r in res)
print(len(res),'nonhalting; cj',a,'cjk',b)
for r in res:
    if isinstance(r[2],tuple) and r[2][1]>0 or (isinstance(r[1],tuple)!=isinstance(r[2],tuple)): print(r)
