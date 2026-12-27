#!/usr/bin/env python3
"""What an absorption leaves, against the assumption merge_big of Emerge.v.

Usage: python3 absorb_check.py [last cycle=1000]     (needs sim2, arrive and p3rem built, see README; 1000 cycles: 1 minute)
The first restarts come from the jump simulator, those from 90 on from the round model started at seed_restart.txt.  At
every absorption the walker's state on arrival is (T, v, n), its lack w = M(n) - v.  Checked:
  - the next restart tape is the walker's blocks, unchanged, then one gap g, then new remains (these begin with 1^7);
  - g >= T + 8 w + 2 * 4^(n + 2)."""
import sys, subprocess
from h import *
import hyb, model
from model import M
sys.set_int_max_str_digits(0)
bad = 0
def look(k, r):
    """r: restart tape before cycle k; the next one, and the check if a walker is absorbed"""
    global bad
    try: return model.cycle(r)[0]
    except model.Arrive as a: st = a.st
    T, v, n = int(st['T']), int(st['v']), st['n']; w = M(n) - v; ks = [int(x) for x in st['ks']]
    r2, _ = hyb.cycle([list(x) for x in r], {}); r2 = [[a, int(b)] for a, b in r2]
    want = [x for i, b in enumerate(ks) for x in ([0, b - (24 if i == 0 else 0)], [1, 6])]; m = len(want)
    if r2[:m] != want: want[0::2] = [[0, b - (24 if i == 0 else 0)] for i, b in enumerate(ks[::-1])]
    g = r2[m][1] + (0 if ks else 24); ok = r2[:m] == want and r2[m][0] == 0 and r2[m + 1] == [1, 7]
    big = g >= T + 8 * w + 2 * 4 ** (n + 2); bad += not (ok and big)
    print('cycle', k, 'walker digits', n, 'blocks', len(ks), 'kept' if ok else 'NOT KEPT', '| gap about 4^%.1f, bound 4^%.1f' % ((g.bit_length() - 1) / 2, ((T + 8 * w + 2 * 4 ** (n + 2)).bit_length() - 1) / 2), 'ok' if big else 'TOO SHORT', flush=True)
    return r2
if __name__ == '__main__':
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    out = subprocess.run([os.path.join(HERE, 'sim2'), TM, '300000000', 'rx'], capture_output=True, text=True).stdout.split('\n')
    lines = [l for l in out if l.startswith('RESTART')]
    for k in range(2, len(lines)):
        g = parse(lines[k - 1].split(' R: ')[1]); g[0][1] += 1; look(k, g)
    r = parse(open(os.path.join(HERE, 'seed_restart.txt')).read().split(' R: ')[1]); r[0][1] += 1
    for k in range(90, top + 1): r = look(k, r)
    print('ALL MATCH' if not bad else '%d BAD' % bad)
