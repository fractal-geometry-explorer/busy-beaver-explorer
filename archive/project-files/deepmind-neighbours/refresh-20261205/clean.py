import json,collections
R=json.load(open('matches.json'))
bad=set()
for r in R:
    if not r['changed'] and r['start']=='A':
        for s in r['sources']:
            if s.startswith('busycoq'): bad.add(s)
bad|={s for r in R for s in r['sources'] if s.split(':')[1].startswith(('Eqv','CubicCap','AntiHydra'))}
print(sorted(bad))
out=[]
for r in R:
    s=[x for x in r['sources'] if x not in bad]
    if not s: continue
    r['sources']=s; out.append(r)
json.dump(out,open('matches_clean.json','w'),indent=1)
ex=[r for r in out if not r['changed']]
print('same table other start:',len(ex))
for r in ex: print(' ',r['holdout'],r['start'],r['mirror'],r['sources'][:3])
one=[r for r in out if r['changed']]
print('one-step holdouts',len({r['holdout'] for r in one}),'non-bulk',len({r['holdout'] for r in one if not r['bulk']}))
