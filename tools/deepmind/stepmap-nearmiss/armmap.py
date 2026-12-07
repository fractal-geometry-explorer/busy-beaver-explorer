import re, nmgen
def arms(path):
    src=open(path).read(); cut=src.index('partial def loop'); lines=src[:cut].split('\n')
    defs=[nmgen.analyse(d) for d in nmgen.parse_defs(lines)]; defs=[d for d in defs if d]
    H=set(d['name'] for d in defs if any(len(b)==1 and b[0].strip()=='none' for _,b in d['arms']))
    ch=True
    while ch:
        ch=False
        for d in defs:
            if d['name'] not in H and any(len(b)==1 and nmgen.call_of(b[0],H) for _,b in d['arms']): H.add(d['name']); ch=True
    out=[]
    for d in defs:
        if d['name'] not in H: continue
        for pats,body in d['arms']:
            if not (len(body)==1 and body[0].strip()=='none'): continue
            r=nmgen.relax(pats)
            if r is None: continue
            rp,costs,vals=r
            # describe each relaxed slot in vals order: plus first, then literals, then []
            desc=[]
            for m in re.finditer(r'\b(\w+|_)\s*\+\s*(\d+)\b',pats): desc.append('>=%s'%m.group(2))
            p2=re.sub(r'\b(\w+|_)\s*\+\s*(\d+)\b','X',pats)
            for m in re.finditer(r'(?<![\w.₀-₉\'])\d+(?![\w])',p2): desc.append('=%s'%m.group(0))
            for m in re.finditer(r'\[\s*\]',p2): desc.append('len=0')
            out.append(dict(fn=d['name'],pats=pats.strip(),slots=desc))
    return out
if __name__=='__main__':
    import sys; print(arms(sys.argv[1]))
