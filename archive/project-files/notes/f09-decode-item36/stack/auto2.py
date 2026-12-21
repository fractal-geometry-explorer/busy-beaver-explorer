import json,subprocess,sys,re
cfg=json.load(open(sys.argv[1])); out=sys.argv[2]; iters=int(sys.argv[3])
for it in range(iters):
    json.dump(cfg,open(out,'w'))
    r=subprocess.run(['python3','tokclose2.py',out],capture_output=True,text=True,timeout=3000).stdout
    lines=r.splitlines(); print('iter',it,lines[0],'F',len(cfg['F']),'H',len(cfg['H'])); sys.stdout.flush()
    if 'fails 0' in lines[0]: print('CLOSED'); break
    added=False
    for L in lines:
        if 'HALT' in L and '->' in L: print('HALT-CEX',L); sys.exit()
        m=re.match(r'(\S+) in (\d+) out (\d+) \| ok up to (\d+)',L)
        if not m: continue
        o=m.group(3)
        # parse o greedily: c, head, then X-runs and separators
        body=o[1:]
        segs=re.split(r'((?:13)+)',body)
        # segs: [head, X, sep, X, sep, ..., last]
        head=segs[0]
        if head and head not in cfg['H']: cfg['H'].append(head); added=True
        for s in segs[2::2]:
            if s=='' : continue
            # split separators on 14 boundaries? keep whole
            if s not in cfg['F'] and s!='14' and not re.fullmatch(r'(14)+',s):
                # allow splitting into Y-separated parts
                parts=[p for p in re.split(r'((?:14)+)',s) if p and not re.fullmatch(r'(14)+',p)]
                for p in parts:
                    if p not in cfg['F']: cfg['F'].append(p); added=True
        if o[0] not in map(str,cfg['c']): cfg['c'].append(int(o[0])); added=True
    if not added: print('no progress'); print(r); break
print(json.dumps(cfg))
