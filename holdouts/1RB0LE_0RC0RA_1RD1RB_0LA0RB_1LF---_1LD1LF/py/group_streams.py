"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the pairing and the alternation of 3 and 21 for the group model, as a
finite closure (replaces steps 1 to 3 of the hand proof in the README).

The group model is the one of unit_groups.py: left of the long unit, groups of two units (3b, 3b + 9d), each holding
an r or not, read the letters a, b, r from the right and send letters to the left; the left end writes a 12, or a 3
or a 21 in turn, and joins the units in twos.  Only b and "holds" decide what a group does, and b never grows, so a
group is one of finitely many states (b, holds), or gone (it then passes letters on).  d and x are left out.

For each boundary between groups we keep the last 3 letters that crossed it.  The closure collects
    W  the 4-letter words that cross boundaries,
    R  triples (letters into a group, its state, letters out of it), the state saying also whether its input is the
       stream r r r ... of the long unit (it is the first group),
    E  pairs (letters into the left end, state of the left end),
letter by letter: a group may read any letter that keeps its input in W (so the closure covers every input, not
only the run's), and a new group starts with its input equal to its output.  An input `r r` means that every group
right of it is gone, so the group is now the first.  The closure starts from the run (rounds 30 to 400 from
step 20,520, as in unit_groups.py) and checks that the rounds after that stay inside it.

Result: W has 29 words, none with `bb` or `aaa`; every new group is (3b, 3b + 9d) with b = 1 or 4 and d >= 0; no
case fails except an r reaching the left end.  So, as long as no r reaches the left end, the 3s and 21s written at
the left end alternate for ever.  What this does not cover: that the group model describes the chain (checked on
375 rounds in unit_groups.py, not proved), and that no r reaches the left end.

    python3 group_streams.py
"""
from collections import Counter
from unit_groups import snapshots, half, grouped

K, H = 4, 3


class Fail(Exception):
    pass


def group(tok, z, first):
    """A group (b, holds) reads z; returns its new state (None: gone) and the letters it sends."""
    b, h = tok
    if not h:
        return ((b, True), 'a') if z == 'r' else (tok, z)
    if z == 'b':
        return (b, False), 'r'
    if z == 'r' and not first:
        raise Fail('r r away from the long unit')
    if b > 1:
        return (b - 1, z == 'r'), 'br'
    if z == 'a':
        if first:
            raise Fail('a reaches the first group')
        return None, 'ba'
    return None, 'br'


def left_end(end, z):
    """The left end (previous letter, next repeat in threes, unit waiting for its partner) reads z."""
    if z == 'r':
        raise Fail('an r reaches the left end')
    prev, rep, wait = end
    u = 4
    if z == prev:
        u, rep = rep, 8 - rep
    if wait is None:
        return (z, rep, u), None
    if not (u >= wait and (u - wait) % 3 == 0):
        raise Fail('a group that is not (3b, 3b + 9d)')
    return (z, rep, None), (wait, False)


def push(h, out):
    ws = []
    for c in out:
        w = h + c
        if len(w) == K:
            ws.append(w)
        h = w[-H:]
    return h, ws


def run(rounds, seed_from):
    """The group model with the letters at every boundary; collects W, R, E from round seed_from on."""
    u = half([u for u, _ in snapshots(6000)][20], '9')
    _, g, wait = grouped(u)
    gs = [[(b, h), '^' * H] for b, _, h in g]     # [state or None, last letters sent]; gone groups are kept
    end, endh = ('a', 1, wait), '^' * H
    W, R, E = set(), set(), set()
    for k in range(rounds):
        rec = k >= seed_from
        word, first, hin = 'r', True, 'r' * H
        for gg in gs:
            t, zs = gg[0], ''
            for c in word:
                if t is None:
                    zs += c
                else:
                    t, o = group(t, c, first)
                    zs += o
            gg[0] = t
            gg[1], ws = push(gg[1], zs)
            if rec:
                W.update(ws)
                R.add((hin, (t, first), gg[1]))
            if t is not None:
                first = False
            hin, word = gg[1], zs
        new = []
        for z in word:
            zs = z
            for ng in new:
                nz = ''
                for c in zs:
                    if ng[0] is None:
                        nz += c
                    else:
                        ng[0], o = group(ng[0], c, False)
                        nz += o
                ng[1], _ = push(ng[1], nz)
                zs = nz
            for c in zs:
                if rec:
                    E.add((endh, end))
                endh, ws = push(endh, c)
                if rec:
                    W.update(ws)
                end, ng = left_end(end, c)
                if ng:
                    new.append([ng, endh])
        gs += new
    clean = lambda s: {x for x in s if '^' not in str(x)}
    return clean(W), clean(R), clean(E)


def close(W, R, E):
    fails = Counter()
    while True:
        size = len(W), len(R), len(E)
        for hin, (t, src), hout in list(R):
            for z in ('r' if src else 'abr'):
                if not src and (hin + z)[-K:] not in W:
                    continue
                first = src or (hin[-1] == 'r' and z == 'r')
                try:
                    t2, o = (None, z) if t is None else group(t, z, first)
                except Fail as e:
                    fails[str(e)] += 1
                    continue
                hout2, ws = push(hout, o)
                W.update(ws)
                R.add(((hin + z)[-H:], (t2, first), hout2))
        for h, end in list(E):
            for z in 'abr':
                if (h + z)[-K:] not in W:
                    continue
                try:
                    end2, ng = left_end(end, z)
                except Fail as e:
                    fails[str(e)] += 1
                    continue
                h2 = (h + z)[-H:]
                E.add((h2, end2))
                if ng:
                    R.add((h2, (ng, False), h2))
        if (len(W), len(R), len(E)) == size:
            return fails


if __name__ == '__main__':
    W, R, E = run(400, 30)
    print(f'from the run (rounds 30 to 400): {len(W)} words, {len(R)} triples, {len(E)} left-end pairs')
    fails = close(W, R, E)
    print(f'closed: {len(W)} words, {len(R)} triples, {len(E)} left-end pairs; failing cases: {dict(fails)}')
    print('bb occurs:', any('bb' in w for w in W), '; aaa occurs:', any('aaa' in w for w in W))
    print('units waiting at the left end for a partner (b of new groups, in threes):',
          sorted({e[2] for _, e in E if e[2] is not None}))
    W2, R2, E2 = run(3000, 400)
    print('rounds 400 to 3000 stay in the closed set:', W2 <= W and R2 <= R and E2 <= E)
