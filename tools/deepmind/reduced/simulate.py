#!/usr/bin/env python3
"""Run DeepMind's segmented macro step maps (cryptids PRs 70-74) in plain Lean, without Mathlib.

For every machine whose proof defines a computable `stepMacro` (or `stepStack`, `next`) and a start
`s₀`, lean_extract.py copies the computable definitions (types, step functions, start) into one file
with a 2-line prelude, and Lean's interpreter iterates the map N times from the start.
Prints: machine, macro steps done (N means no `none`, i.e. no halt), size of the final state's repr.

usage: simulate.py CRYPTIDS_CHECKOUT LEAN_BINARY [N] [OUT.json]
"""
import re, glob, os, subprocess, json, sys, tempfile
from lean_extract import extract, HDR

root, LEAN = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
OUT = sys.argv[4] if len(sys.argv) > 4 else None
A = os.path.join(root, 'BusyBeaver/BB6/Accelerations/SegmentedReduction/')
res = {}
tmp = tempfile.mkdtemp()
for f in sorted(glob.glob(A + 'M_*.lean')):
    stem = f[:-5]
    m = os.path.basename(stem)[2:].replace('HHH', '---')
    files = sorted(glob.glob(stem + '/*.lean')) or [f]
    body = '\n\n'.join(extract(files))
    fn = st = None
    for cand in ['stepMacro', 'stepStack', 'next']:
        mm = re.search(r'^def ' + cand + r'\b([^\n]*)', body, re.M)
        if mm:
            fn, sig = cand, mm.group(1)
            break
    for cand in ['s₀', 's0', 'startState', 'start']:
        if re.search(r'^def ' + cand + r'\b', body, re.M):
            st = cand
            break
    if not fn or not st:
        continue
    ar = sig.split(':', 1)[1].count('→') if re.match(r'\s*:', sig) else len(re.findall(r'\(\w+\s*:', sig))
    app = {1: f'{fn} s', 2: f'{fn} s.1 s.2', 3: f'{fn} s.1 s.2.1 s.2.2'}.get(ar)
    if not app:
        continue
    drv = f'''
def runIt (n : Nat) : Nat × Nat := Id.run do
  let mut s := {st}
  for i in [0:n] do
    match {app} with
    | none => return (i, (reprStr s).length)
    | some s' => s := s'
  return (n, (reprStr s).length)
#eval runIt {N}
'''
    p = os.path.join(tmp, 'm.lean')
    open(p, 'w').write(HDR + body + '\n' + drv)
    try:
        out = subprocess.run([LEAN, p], capture_output=True, text=True, timeout=300).stdout
    except subprocess.TimeoutExpired:
        out = 'TIMEOUT'
    mm = re.search(r'^\((\d+), (\d+)\)', out, re.M)
    if mm:
        res[m] = {'macro_steps': int(mm.group(1)), 'repr_size': int(mm.group(2)), 'step_fn': fn}
        print(m, mm.group(1), mm.group(2), flush=True)
    else:
        print(m, 'did not compile', flush=True)
if OUT:
    json.dump(res, open(OUT, 'w'), indent=1)
