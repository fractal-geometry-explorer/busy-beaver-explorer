import json, re, os, sys, math
def lg(t):
    t=re.sub(r'<[^>]+>', lambda m: '^' if m.group(0)=='<sup>' else '', t).replace('&middot;','*').replace('&times;','*').replace(',','')
    m=re.search(r'first ([\d.]+)\*10\^([\d.]+)', t)
    if m: return float(m.group(2))+math.log10(float(m.group(1)))
    m=re.search(r'first 10\^([\d.]+)', t)
    if m: return float(m.group(1))
    m=re.search(r'first ([\d.]+) steps', t)
    if m: return math.log10(float(m.group(1)))
    return None
def best(m):
    p='/home/user/busy-beaver-explorer/holdouts/%s/status.json'%m
    if not os.path.exists(p): return None, None
    d=json.load(open(p)); b=(None,None)
    for c in d.get('claims',[]):
        t=c.get('title','')
        if 'No halt in the first' in t:
            v=lg(t)
            if v is not None and (b[0] is None or v>b[0]): b=(v,t)
    return b
if __name__=='__main__':
    for m in sys.argv[1:]: print(m, best(m))
