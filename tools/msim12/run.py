#!/usr/bin/env python3
"""Exact macro runs with 12-cell blocks for open holdouts (27 December 2026).

tools/msim12/msim.c is holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c with a lazily filled window table.
For each machine: run it from blank tape for SECONDS of wall-clock time with blocks of K = 12 cells, then check the
macro simulator against the direct simulator tools/c/tmrun.c after CHECK steps (same state, head and tape), using
verify_one of holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py.  Results go to results.json:
{machine (or machine:K for blocks other than 12): {K, seconds, steps, checked}}.

    python3 tools/msim12/run.py SECONDS MACHINE[:K] ...     # run and check these machines (4 at a time; K = 12 by default;
                                                            # K > 12 uses msimc.c, whose window table is a cache)
    python3 tools/msim12/run.py table                   # the results
"""
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'holdouts', '1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---', 'py'))
import deep  # noqa: E402

DATA = os.path.join(HERE, 'results.json')
K = 12
CHECK = '1e8'


def one(msim, tmrun, m, seconds):
    m, k = (m.split(':')[0], int(m.split(':')[1])) if ':' in m else (m, K)
    if k > K:
        msim = msim + 'c'
    out = subprocess.run([msim, m, str(k), '1e36', '-', '0', 'r', str(seconds)], capture_output=True, text=True).stdout
    p = out.strip().split('\n')[-1].split()
    if p[0] == 'HALT':
        return m, dict(K=k, seconds=seconds, result='halt', steps=int(p[1]))
    steps = int(p[3] if p[1] == 'cap' else p[2])
    checked = deep.verify_one(msim, tmrun, m, k, CHECK)
    return m, dict(K=k, seconds=seconds, result='cap' if p[1] == 'cap' else 'running', steps=steps, checked=checked)


def main():
    if sys.argv[1] == 'table':
        for m, r in sorted(json.load(open(DATA)).items(), key=lambda x: x[1]['steps']):
            print('%s K=%d %.3e steps (%s), checked against the direct run at %s' % (m.split(':')[0], r['K'], r['steps'], r['result'], r['checked']))
        return
    seconds = float(sys.argv[1])
    exe = os.path.join(tempfile.gettempdir(), 'msim12')
    subprocess.run(['gcc', '-O2', '-o', exe, os.path.join(HERE, 'msim.c')], check=True)
    subprocess.run(['gcc', '-O2', '-o', exe + 'c', os.path.join(HERE, 'msimc.c')], check=True)
    tm = deep.build(os.path.join(ROOT, 'tools', 'c', 'tmrun.c'), 'tmrun')
    d = json.load(open(DATA)) if os.path.exists(DATA) else {}
    with ThreadPoolExecutor(4) as ex:
        for m, r in ex.map(lambda m: one(exe, tm, m, seconds), sys.argv[2:]):
            d[m if r['K'] == K else '%s:%d' % (m, r['K'])] = r
            print(m, r, flush=True)
            json.dump(d, open(DATA, 'w'), indent=1, sort_keys=True)


if __name__ == '__main__':
    main()
