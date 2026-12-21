import json,glob,re,math,sys,os
H='/home/user/busy-beaver-explorer/holdouts'
num=r'(?:(\d+(?:\.\d+)?)\s*(?:·|&middot;|x|×)\s*)?(?:10<sup>([\d,]+)</sup>|10\^([\d,]+))|([\d][\d,]*)'
rx=re.compile(r'(?:'+num+r')\s*(?:steps|machine steps)')
def lg(m):
    a,e1,e2,plain=m.groups()
    if e1 or e2:
        e=int((e1 or e2).replace(',','')); return e+(math.log10(float(a)) if a else 0)
    v=int(plain.replace(',','')); return math.log10(v) if v>0 else 0
def bounds(s):
    best={'lean':None,'any':None}
    for c in s['claims']:
        t=c['title']
        if not re.search(r'(?i)no halt|without a halt|without halting|does not halt in',t): continue
        vals=[lg(m) for m in rx.finditer(t)]
        if not vals: continue
        v=max(vals)
        k='lean' if c['level'] in('kernel','native') else 'any'
        if c['level'] in ('heuristic','open'): continue
        for kk in (['lean','any'] if k=='lean' else ['any']):
            if best[kk] is None or v>best[kk][0]: best[kk]=(v,c['level'],re.sub('<[^>]+>','',t))
    return best
if __name__=='__main__':
    out={}
    for f in sorted(glob.glob(H+'/*/status.json')):
        s=json.load(open(f)); out[s['machine']]=bounds(s)
    import collections
    print(sum(1 for v in out.values() if v['lean']), sum(1 for v in out.values() if v['any']))
    c=collections.Counter(round(v['lean'][0]) for v in out.values() if v['lean']); print(sorted(c.items()))
    json.dump(out,open('bounds.json','w'),indent=0)
