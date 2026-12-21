#!/usr/bin/env python3
"""longrun driver: run armc over a machine list with a list of configurations; stop at the first closure per machine.
usage: armcsweep.py MACHINES.txt CONFIGS.txt SHARD NSHARDS
CONFIGS: lines 'K mode mirror TLIM SEEDT SEEDN DSCHED'.  Results (per machine: the output line of each configuration
tried) are in the checkpoint (state.pkl); closed tables in dfa/."""
import os, sys, subprocess, time, longrun
ms = [l.split()[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
cf = [l.split() for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')]
sh, ns = int(sys.argv[3]), int(sys.argv[4])
ms = [m for i, m in enumerate(ms) if i % ns == sh]
st = longrun.load(default={"done": {}, "closed": {}})
last = time.time()
for m in ms:
    if m in st["done"]: continue
    outs = []
    for k, mode, mir, tl, seedt, seedn, dsched in cf:
        os.makedirs(os.path.join(os.environ.get('LR_CKPT', '.'), 'dfa'), exist_ok=True)
        dfa = os.path.join(os.environ.get('LR_CKPT', '.'), 'dfa', '%s_%s%s%s.dfa' % (m, k, mode, mir))
        env = dict(os.environ, TLIM=tl, SEEDT=seedt, SEEDN=seedn, DSCHED=dsched)
        try:
            r = subprocess.run(['./armc', m, k, mode, mir, '1000000', '3000000', dfa], capture_output=True, text=True, timeout=float(tl) + 120, env=env).stdout.strip()
        except subprocess.TimeoutExpired:
            r = '%s UNKNOWN timeout K=%s mode=%s mir=%s' % (m, k, mode, mir)
        if not r: r = '%s UNKNOWN crash K=%s mode=%s mir=%s' % (m, k, mode, mir)
        outs.append(r)
        if 'NONHALT' in r: st["closed"][m] = r; break
    st["done"][m] = outs
    if time.time() - last > 120 or 'NONHALT' in outs[-1]:
        longrun.save(st, progress="done=%d/%d closed=%d" % (len(st["done"]), len(ms), len(st["closed"]))); last = time.time()
longrun.save(st, progress="FINISHED done=%d closed=%d" % (len(st["done"]), len(st["closed"])))
