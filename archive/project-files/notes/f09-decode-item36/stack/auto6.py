import json,subprocess,sys,re
cfg=json.load(open(sys.argv[1])); out=sys.argv[2]; iters=int(sys.argv[3])
for it in range(iters):
    json.dump(cfg,open(out,'w'))
    r=subprocess.run(['python3','chk6.py',out],capture_output=True,text=True,timeout=3000).stdout
    lines=r.splitlines(); print('iter',it,lines[0],'S',len(cfg['S']),'TF',len(cfg['TF']),'H',len(cfg['H'])); sys.stdout.flush()
    if 'fails 0' in lines[0]: print('CLOSED'); break
    added=[]
    for L in lines:
        if 'HALT' in L and ' in ' in L: print('HALT-CEX',L); sys.exit()
        m=re.match(r'(\S+) in (\d+) out (\d+) \| ok up to (\d+)',L)
        if not m: continue
        o=m.group(3); body=o[1:]
        parts=re.split(r'(?:13){2,}',body)
        if len(parts)==1: continue
        if parts[0] not in cfg['H']: cfg['H'].append(parts[0]); added.append(('H',parts[0]))
        for p in parts[1:-1]:
            if p not in cfg['S']: cfg['S'].append(p); added.append(('S',p))
        t=parts[-1]
        if t.endswith('13'):
            for p in re.split(r'(?:14)+',t[:-2]):
                if p and p not in cfg['TF']: cfg['TF'].append(p); added.append(('TF',p))
    print('  added',added[:12])
    if not added: print('no progress'); print('\n'.join(lines[-12:])); break
