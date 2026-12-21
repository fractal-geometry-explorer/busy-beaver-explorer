"""Screen of the tape right of the groups during overflow excursions (the "old tape" Y), in the macro model of
group_macro.py (proved pass + simulated end moves and overflows).

Every overflow writes a prefix PC (overflow word + converted counter) in front of the current Y. At each
B-at-the-right moment the script splits Y as  h . (suffix of the chunk list of the last overflow), where the chunk
list is  PC . F . (older chunks)  and F is the front word h current at that overflow (a frozen front).  It reports
the front words h, the frozen words F, the chunk patterns, the longest run of 0s inside Y and whether Y contains 11.

usage: python3 old_tape_screen.py SEED TAPES PASSES
"""
import sys, random, collections
from group_macro import core, end_transition, overflow, local, gcells, ystr, Blank

def decompose(ys, struct):
    full = ''.join(w for _, w in struct)
    i = 0
    while i < min(len(ys), len(full)) and ys[-1 - i] == full[-1 - i]: i += 1
    h = ys[:len(ys) - i]; cut = len(full) - i
    out = []; pos = 0
    for kind, w in struct:
        a, b = pos, pos + len(w); pos = b
        if b <= cut: continue
        out.append((kind, w[max(0, cut - a):], cut > a))
    return h, out

def main(seed, N, K):
    rnd = random.Random(seed); alpha = [(p, q) for p in range(2, 7) for q in (1, 3, 4, 5, 7, 10)]
    H = collections.Counter(); FW = collections.Counter(); PAT = collections.Counter()
    OV = collections.Counter(); CTX = collections.Counter(); Z = collections.Counter(); n11 = 0; frames = 0; ovf = 0; mism = 0
    for t in range(N):
        gs = []
        for i in range(rnd.randint(1, 6)):
            gs.append(rnd.choice(alpha)); gs += [(2, 2)] * rnd.randint(0, 3)
        e = rnd.choice([1, 3]); Y = [Blank()] if e == 1 else [0, 1] * (e - 1) + [Blank()]
        struct = [('E', ystr(Y))]
        for k in range(K):
            r = core(gs)
            if r[0] == 'ok': gs, Y, st = end_transition(r[1], Y)
            elif r[0] == 'overflow':
                _, pre, g = r; old = ystr(Y); h, suf = decompose(old, struct)
                gs, Y, st = overflow(pre, g, Y); new = ystr(Y); ovf += 1
                OV[(new[:len(new)-len(old)][-8:], h, old[len(h):len(h)+12])] += 1
                if not new.endswith(old): mism += 1; struct = [('E', new)]; continue
                struct = [('PC', new[:len(new) - len(old)])] + ([('F', h)] if h else []) + [(kd, w) for kd, w, _ in suf]
                continue
            elif r[0] == 'Eend':
                _, P, rr = r
                reading = gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else:
                print('stuck at pass', k); break
            ys = ystr(Y); frames += 1
            body = ys.replace('_', '')
            if '11' in body: n11 += 1
            Z[max((len(x) for x in body.split('1')[1:-1]), default=0)] += 1
            h, suf = decompose(ys, struct); H[h] += 1
            PAT[('h',) + tuple(kd + ('*' if c else '') for kd, w, c in suf)[:5]] += 1
            for i, (kd, w, c) in enumerate(suf):
                if kd == 'F' and not c: FW[w] += 1
                if kd == 'F' and i > 0:
                    prevw = ''.join(x[1] for x in suf[:i])
                    CTX[(prevw[-6:], w)] += 1
    print('frames', frames, 'overflows', ovf, 'mismatches', mism)
    print('Y contains 11:', n11, ' longest inner run of 0s:', dict(sorted(Z.items())))
    print('front words h:', dict(H.most_common()))
    print('frozen words F:', dict(FW.most_common()))
    print('Y at overflow (first 10, h):')
    for p, n in OV.most_common(30): print('  ', n, p)
    print('context before F (last 6 cells, F):')
    for p, n in sorted(CTX.items()): print('  ', n, p)
    print('chunk patterns:')
    for p, n in PAT.most_common(20): print('  ', n, ' '.join(p))

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
