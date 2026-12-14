"""c/hybrid_far.cpp --trace against the machine (py/fref.py's plain simulator): every node it prints must be the
machine's configuration at the step count it prints.  Random small nodes, 40 moves each, half of them with RAWGAP=0.

    g++ -O2 -o /tmp/hybrid_far c/hybrid_far.cpp && python3 py/trace_check.py /tmp/hybrid_far SEED COUNT
"""
import os, subprocess, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fref
BIN = './hybrid_far'
def check(nd, K, envv=None):
    args = [BIN, '--trace', str(K), nd[0], str(nd[1]), str(nd[2])] + [str(x) for b in nd[3] for x in b]
    out = subprocess.run(args, capture_output=True, text=True, env=envv or {}).stdout.split('\n')
    if not any(out): return 'empty'
    if len([x for x in out if x]) < K and not any(x.startswith('halt') for x in out): return 'short'
    L, R, st = fref.tape_of(nd); pad = 100
    cells = [0] * pad + L + R + [0] * pad; h = pad + len(L); s = 0
    for line in out:
        if not line: continue
        if line.startswith('halt'):
            tgt = int(line.split()[1])
        else:
            a, b = line.split('|'); f = a.split(); tgt = int(f[0]); e = list(map(int, b.split()))
            node = (f[1], int(f[2]), int(f[3]) if f[1] != 't' else 0, [(e[i], e[i + 1]) for i in range(0, len(e), 2)])
            if f[1] == 't': node = ('t', int(f[2]), 0, node[3])
        while s < tgt:
            if h < 1 or h >= len(cells) - 1:
                ext = [0] * len(cells)
                if h < 1: cells = ext + cells; h += len(ext)
                else: cells = cells + ext
            t = fref.TR[(st, cells[h])]
            if t is None: return ('machine halted early', s, line)
            cells[h] = t[0]; h += t[1]; st = t[2]; s += 1
        if line.startswith('halt'):
            return 'ok-halt' if fref.TR[(st, cells[h])] is None else ('bad halt', line)
        if fref.norm_cfg(cells, h, st) != fref.cfg_of(node): return ('MISMATCH', line)
    return 'ok'
if __name__ == '__main__':
    BIN = sys.argv[1]; random.seed(int(sys.argv[2])); res = {}
    for it in range(int(sys.argv[3])):
        k = random.choice('ddddtp'); a = random.randint(0, 14); b = random.randint(0, 9)
        e = [(random.choice([0, 0, 0, 1, 1, 2, 3, 4, 5, 7]), random.randint(0, 9)) for _ in range(random.randint(0, 4))]
        nd = (k, a, b if k != 't' else 0, e)
        r = check(nd, 40, {'RAWGAP': '0'} if it % 2 else {})
        key = r if isinstance(r, str) else r[0]
        res[key] = res.get(key, 0) + 1
        if not isinstance(r, str) and res[key] < 4: print(nd, r)
    print(res)
