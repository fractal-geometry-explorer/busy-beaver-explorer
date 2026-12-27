#!/usr/bin/env python3
"""Turn feat.c output (one JSON line per machine) and the transition table into a feature table.

usage: features.py feats.jsonl features.tsv grams.tsv
Every feature is unchanged by mirroring the machine; behaviour features are also unchanged by renaming states.
Side A is the side of the start cell on which the tape reaches further at 10^8 steps, side B the other.
The second output lists, per machine, the 12-cell windows of the tape at 10^8 steps with their counts.
"""
import json, math, sys

def lg(x): return math.log10(max(x, 1e-9))

def table_features(m):
    st = m.split('_'); tr = {}
    for q, s in enumerate(st):
        for b in (0, 1):
            t = s[3*b:3*b+3]
            tr[q, b] = None if t[0] == '-' else (int(t[0]), t[1], ord(t[2]) - 65)
    hq, hb = [k for k, v in tr.items() if v is None][-1]   # two machines have two undefined transitions
    d = [v for v in tr.values() if v]
    f = {}
    f['t_halt_reads1'] = hb
    f['t_write1'] = sum(v[0] for v in d)
    f['t_flip'] = sum(v[0] != b for (q, b), v in tr.items() if v)
    f['t_flip0'] = sum(v[0] != b for (q, b), v in tr.items() if v and b == 0)
    nL = sum(v[1] == 'L' for v in d); f['t_dir_imbalance'] = abs(11 - 2*nL)
    f['t_selfloop'] = sum(v[2] == q for (q, b), v in tr.items() if v)
    f['t_selfloop_flip'] = sum(v[2] == q and v[0] != b for (q, b), v in tr.items() if v)
    f['t_onedir_states'] = sum(1 for q in range(6) if tr[q, 0] and tr[q, 1] and tr[q, 0][1] == tr[q, 1][1])
    f['t_samenext_states'] = sum(1 for q in range(6) if tr[q, 0] and tr[q, 1] and tr[q, 0][2] == tr[q, 1][2])
    f['t_into_halt_state'] = sum(v[2] == hq for v in d)
    o = tr[hq, 1-hb]
    f['t_halt_other_write'] = o[0]; f['t_halt_other_self'] = int(o[2] == hq)
    f['t_two_cycles'] = sum(1 for (q, b), v in tr.items() if v and v[2] > q
                            and any(tr[v[2], c] and tr[v[2], c][2] == q for c in (0, 1)))
    # distinct successors per state, summed; states reachable in one step from 0-reads only
    f['t_distinct_next'] = sum(len({tr[q, b][2] for b in (0, 1) if tr[q, b]}) for q in range(6))
    return f

def behaviour_features(r):
    cp = r['cp']; c = cp[-1]; p = cp[-2]; pp = cp[-3]
    hs, hb = r['hs'], r['hb']
    f = {}
    A = 'L' if c['L'] >= c['R'] else 'R'; B = 'R' if A == 'L' else 'L'
    w = c['L'] + c['R'] + 1
    f['b_extA'] = lg(c[A]); f['b_extB'] = lg(c[B] + 1)
    f['b_growA'] = lg(c[A]) - lg(p[A]); f['b_growB'] = lg(c[B] + 1) - lg(p[B] + 1)
    f['b_growA_prev'] = lg(p[A]) - lg(pp[A] + 1); f['b_growB_prev'] = lg(p[B] + 1) - lg(pp[B] + 1)
    f['b_density'] = c['ones'] / w
    f['b_densityA'] = c['ones' + A] / (c[A] + 1); f['b_densityB'] = c['ones' + B] / (c[B] + 1)
    f['b_rle'] = c['rle'] / w
    f['b_rleA'] = c['rle' + A] / (c[A] + 1); f['b_rleB'] = c['rle' + B] / (c[B] + 1)
    f['b_max1'] = lg(c['max1'] + 1) / lg(w); f['b_max0'] = lg(c['max0'] + 1) / lg(w)
    f['b_fresh'] = c['fresh'] / w; f['b_changed'] = c['changed'] / w
    f['b_turnrate'] = lg(c['turns'] / c['n'])
    f['b_turns_grow'] = lg(c['turns'] / c['n']) - lg(p['turns'] / p['n'])
    f['b_turnedgeA'] = lg((c['te' + A] + 1) / c['turns']); f['b_turnedgeB'] = lg((c['te' + B] + 1) / c['turns'])
    s = sum(c['sw']) or 1
    for i, n in enumerate(('tiny', 'short', 'mid', 'long')): f['b_sweep_' + n] = c['sw'][i] / s
    f['b_d8'] = c['d8']; f['b_h8'] = c['h8']; f['b_d12'] = lg(c['d12']); f['b_h12'] = c['h12']
    f['b_d12_grow'] = lg(c['d12']) - lg(p['d12'])
    f['b_period_fit'] = c['perf']; f['b_period'] = lg(c['per'])
    f['b_lz'] = lg(c['lz']) / lg(w); f['b_lz_grow'] = (lg(c['lz']) - lg(p['lz'])) - (lg(w) - lg(p['L'] + p['R'] + 1))
    tr = sorted((x / c['n'] for i, x in enumerate(c['tr']) if i != 2*hs + hb), reverse=True)[:11]
    for i, x in enumerate(tr): f['b_tr%02d' % i] = lg(x + 1e-9)
    f['b_tr_unused'] = sum(x == 0 for x in tr)
    f['b_tr_entropy'] = -sum(x * math.log2(x) for x in tr if x > 0)
    near = c['tr'][2*hs + 1 - hb] / c['n']; nearp = p['tr'][2*hs + 1 - hb] / p['n']
    f['b_haltstate'] = lg(near + 1e-9); f['b_haltstate_grow'] = lg(near + 1e-9) - lg(nearp + 1e-9)
    dec = c['dec'] if A == 'L' else c['dec'][::-1]; sd = sum(dec) or 1
    f['b_head_endA'] = dec[0] / sd; f['b_head_endB'] = dec[9] / sd
    f['b_head_mean'] = sum((i + .5) / 10 * x for i, x in enumerate(dec)) / sd
    f['b_head_mid'] = sum(dec[3:7]) / sd
    f['b_head_pos'] = (c['pos'] + c['L']) / w if A == 'L' else (c['R'] - c['pos']) / w
    return f

def main():
    rows = []; grams = {}
    for line in open(sys.argv[1]):
        r = json.loads(line)
        grams[r['m']] = r['cp'][-1]['g12']
        f = {'m': r['m']}; f.update(table_features(r['m'])); f.update(behaviour_features(r)); rows.append(f)
    rows.sort(key=lambda f: f['m'])
    cols = list(rows[0])
    with open(sys.argv[2], 'w') as out:
        out.write('\t'.join(cols) + '\n')
        for f in rows: out.write('\t'.join(f['m'] if k == 'm' else ('%.5g' % f[k]) for k in cols) + '\n')
    with open(sys.argv[3], 'w') as out:      # 12-cell windows of the tape at 10^8 steps: index:count, index read as binary
        for f in rows: out.write(f['m'] + '\t' + ' '.join('%d:%d' % (i, n) for i, n in grams[f['m']]) + '\n')

if __name__ == '__main__': main()
