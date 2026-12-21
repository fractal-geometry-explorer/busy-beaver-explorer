import json,sys,glob,os
sys.path.insert(0,'.')
from summ import parse
B=json.load(open('build.json'))
rows={}
for f in sorted(glob.glob('out/m*.txt')):
    b=os.path.basename(f)[:-4]
    last=[l for l in open(f) if l.startswith(('END','HALT'))]
    if not last:
        prog=[l for l in open(f) if l.startswith('PROG')]
        if not prog: continue
        last=prog[-1:]
    kind,n,hist,first=parse(last[-1].strip())
    tot={}
    for o,d in hist.items():
        for k,c in d.items(): tot[k]=tot.get(k,0)+c
    small=[k for k in sorted(tot) if k<63]
    dmin=small[0] if small else None
    octs=sorted(hist)
    late=[o for o in octs if o>=octs[-1]-3]  # last 4 octaves (n/16 .. n)
    late_min=min([k for o in late for k in hist[o] if k<63],default=None)
    late_cnt=sum(hist[o].get(dmin,0) for o in late) if dmin is not None else 0
    last_oct_small={}
    for d in (1,2,3):
        os_=[o for o in octs if hist[o].get(d)]
        last_oct_small[d]=max(os_) if os_ else None
    if kind=='HALT': cls='HALT'
    elif dmin is None: cls='no-approach'
    elif late_min==dmin and late_cnt>=100: cls='door-blocked'      # approached all the time, never hit
    elif late_min is None or late_min>dmin or late_cnt<10: cls='receding'
    else: cls='sparse'
    rows[b]=dict(machine=B[b]['machine'],kind=kind,steps=n,dmin=dmin,count_dmin=tot.get(dmin,0) if dmin is not None else 0,
                 first_dmin=first[dmin] if dmin is not None else None,late_min=late_min,late_count_dmin=late_cnt,
                 last_octave_with_d={str(k):v for k,v in last_oct_small.items()},totals={str(k):v for k,v in sorted(tot.items())},cls=cls)
json.dump(rows,open('odds.json','w'),indent=1)
from collections import Counter
print(Counter(r['cls'] for r in rows.values()))
for b,r in rows.items(): print(b,r['machine'],r['kind'],r['cls'],'dmin=%s x%d first=%s late_min=%s late#=%d'%(r['dmin'],r['count_dmin'],r['first_dmin'],r['late_min'],r['late_count_dmin']))
