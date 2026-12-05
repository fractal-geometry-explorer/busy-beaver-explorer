"""Summarize cut-reserve runs: for each fastturn output (init_k<K>_r<R>.out), the first event and whether it halted.

usage: python3 cutsummary.py OUTDIR [OUTDIR ...] > cut_results.json
Identical starting tapes (same content) are counted once.
"""
import glob, hashlib, json, os, re, sys

rows, seen = [], set()
for d in sys.argv[1:]:
    for o in sorted(glob.glob(os.path.join(d, 'init_k*_r*.out'))):
        init = o[:-4] + '.txt'
        h = hashlib.sha256(open(init, 'rb').read()).hexdigest() if os.path.exists(init) else o
        if h in seen:
            continue
        seen.add(h)
        k, r = map(int, re.search(r'init_k(\d+)_r(\d+)', o).groups())
        txt = open(o).read()
        m = re.search(r'HALT turn (\d+) pos (-?\d+)', txt)
        e = re.search(r'EVENT turn (\d+): b (\d+) -> (\d+), n (\d+)', txt)
        if m and (not e or int(m.group(1)) <= int(e.group(1))):
            res = {'outcome': 'halt', 'turns_after_cut': int(m.group(1))}
        elif e:
            res = {'outcome': 'era change', 'turns_after_cut': int(e.group(1)),
                   'block_absorbed': int(e.group(3)) - int(e.group(2)), 'new_block': int(e.group(4))}
        else:
            last = re.findall(r'turn (\d+) N', txt)
            res = {'outcome': 'no event yet', 'turns_after_cut': int(last[-1]) if last else 0}
        rows.append(dict(reach_at_cut=k, reserve_kept=r, **res))
json.dump(rows, sys.stdout, indent=1)
print()
