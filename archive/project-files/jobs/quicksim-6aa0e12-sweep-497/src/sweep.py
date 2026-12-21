#!/usr/bin/env python3
"""Sweep sligocki Quick_Sim (commit 6aa0e12, 3 Dec 2026) over open BB(6) holdouts.
One run per machine, TIMEOUT seconds each, 4 in parallel. Results: $LR_CKPT/res/<machine>.txt (write-once)."""
import os, subprocess, sys, tarfile, concurrent.futures as cf, re, time
CK = os.environ.get('LR_CKPT', './ckpt'); RES = os.path.join(CK, 'res'); os.makedirs(RES, exist_ok=True)
TIMEOUT = int(os.environ.get('QS_TIMEOUT', '40'))
CODE = '/tmp/qs_code/Code'
if not os.path.exists(CODE + '/Quick_Sim.py'):
    os.makedirs('/tmp/qs_code', exist_ok=True)
    tarfile.open('code.tgz').extractall('/tmp/qs_code', filter='data')
try:
    import gmpy2, google.protobuf, psutil  # noqa
except ImportError:
    subprocess.run([sys.executable, '-m', 'pip', 'install', '-q', 'gmpy2', 'protobuf>=6.31', 'psutil'], check=True)
ms = [l.strip() for l in open('machines.txt') if l.strip()]
todo = [m for m in ms if not os.path.exists(os.path.join(RES, m + '.txt'))]
def classify(out):
    if 'proven Infinite' in out:
        r = re.search(r'Reason: (\S+)', out); return 'INF ' + (r.group(1) if r else '?')
    if 'Turing Machine Halted' in out: return 'HALT'
    if 'Undefined transition' in out: return 'HALT_UNDEF'
    if 'Expression too complex' in out: return 'TOO_COMPLEX'
    if 'Unexpected sim exit' in out: return 'UNEXPECTED'
    return 'TIMEOUT'
def run(m):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, '-u', CODE + '/Quick_Sim.py', '--print-time=10', '--print-rules', m],
                           capture_output=True, text=True, timeout=TIMEOUT, cwd='/tmp')
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired as e:
        out = (e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or '')) + \
              (e.stderr.decode() if isinstance(e.stderr, bytes) else (e.stderr or ''))
    c = classify(out)
    span = re.findall(r'Max Span: (.*)', out); rules = re.findall(r'Rules by level: (.*)', out); loops = re.findall(r'Loops: (\S+)', out)
    head = f"{m}\t{c}\t{time.time()-t:.1f}s\tspan={span[-1] if span else ''}\trules={rules[-1] if rules else ''}\tloops={loops[-1] if loops else ''}\n"
    tail = out[-200000:]
    tmp = os.path.join(RES, m + '.txt.tmp')
    with open(tmp, 'w') as f: f.write(head + tail + '\n')
    os.rename(tmp, os.path.join(RES, m + '.txt'))
    return m, c
with cf.ThreadPoolExecutor(4) as ex:
    for i, (m, c) in enumerate(ex.map(run, todo)):
        done = len(os.listdir(RES))
        with open(os.path.join(CK, 'PROGRESS.tmp'), 'w') as f: f.write(f'{done}/{len(ms)} last {m} {c}\n')
        os.rename(os.path.join(CK, 'PROGRESS.tmp'), os.path.join(CK, 'PROGRESS'))
        if c != 'TIMEOUT': print(m, c, flush=True)
lines = []
for m in ms:
    with open(os.path.join(RES, m + '.txt')) as f: lines.append(f.readline())
open(os.path.join(CK, 'summary.tsv.tmp'), 'w').writelines(lines)
os.rename(os.path.join(CK, 'summary.tsv.tmp'), os.path.join(CK, 'summary.tsv'))
