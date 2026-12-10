"""Can a Zone simulator (`holdouts/*/lean/Zone.lean`) answer `stuck` because the head meets the block in a way no
rule covers?  Decided for every tail and every block length at once, with the pushdown abstraction of `pds.py`.

The Zone simulator keeps a tape `left-zone  m^k  right-zone`; the head works cell by cell inside a zone and crosses
the block whole by a shift rule.  It answers `stuck` (besides fuel) when

* in the left zone, the head steps onto the block and no rightward rule `(q, u, w = m)` has `u` as a prefix of the
  cells behind it, or
* in the right zone, the head stands next to the block, no leftward rule matches the cells from the head on, and
  the machine moves left.

Here each zone is one pushdown run with the block as the wall (the left zone is mirrored): the cells between the
head and the block are exact, the other side is cut to K cells (beyond them anything).  A crossing ends the run and
gives an entry into the other zone: its state, its block word, the cells the rule carried (`u`) and what is known of
the zone it enters (the K cells left there when the head last left it, or anything).  The entries are iterated to a
fixpoint.  The result over-approximates every run of the simulator from the given starts, for every tail and every
`k`, and ignores the simulator's stop predicate (a run that would have stopped is continued, which only adds
behaviours).

    python3 zone.py MACHINE_KEY [--K 8]        (machines: see CONFIGS)
"""
import argparse
import itertools
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pds  # noqa: E402
import regex  # noqa: E402


def W(s):
    return ''.join(s.split())


# Rules as in the machines' Reduction.lean: (state, u, w, v) with words written as 0/1 strings.
CONFIGS = {
    # 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD (Reduction.lean, roundMap): start `ini c T`, c in 1..3, T any.
    '176107': {
        'tm': '1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD',
        'rulesR': [('A', '', '0111', '1001'), ('D', '', '1101', '0110')],
        'rulesL': [('A', '1', '1001', '1101'), ('F', '0', '0110', '1111'), ('C', '1', '1001', '1111'),
                   ('D', '0', '0110', '0111')],
        # (zone, state, block word, stack regex (head first, toward the block), far regex, far-then)
        # left zone: a = [] (blank beyond), b = 01101101110111; right zone content o = 01110 1^c T
        'starts': [('L', 'A', '0111', W('0110110111 0111'), '', '0')],
        'right0': ['01110(1|11|111).*'],  # the right zone's list at the start: 0111 0 1^c T, T any word
        # the left zone beyond the K cells, nearest first (from concrete runs: suffixes of (0110)* 0101)
        'left_far': '((0|10|110)?(0110)*0101|101|01|1)?',
        # decode: z = L, D, a = [] (the left list empty), m = 1111, b = 001110 1^j
        'stops': [('L', '1111', 'D', '0011101*', 'empty')],
    },
    # 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC (Reduction.lean, stepMap): starts ini1 and ini2.
    '3292': {
        'tm': '1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC',
        'rulesR': [('C', '0', '110', '011'), ('A', '0110', '110', '111')],
        'rulesL': [('F', '1', '111', '110')],
        # ini1 W B1 B2: a = W (any), b = 0 (110)^B1 with B1 = |W| + 2; ini2 r L B: a = 111 (011)^r 1 L, b = (110)^B,
        # B = |L| + 14.  Not closed: decodeJ / decodeS are not applied as stops yet (see README).
        'starts': [('L', 'A', '110', '0110110(110)*', '.*', '.'),
                   ('L', 'F', '110', '(110)' * 14 + '(110)*', '111(011)?1.*', '.')],
        'right0': ['(110)*1'],                                      # o = (110)^B2 1, then blank
    },
}


def find(rules, q, m, ctx, complete):
    """Rules matching state q and block word m with u a prefix of the list ctx, in Lean's order (`find` takes the
    first that matches): [('maybe', r), ..., ('yes', r)].  `complete`: ctx is the whole list; otherwise only its
    first cells are known, and a rule whose u is longer is only possible."""
    out = []
    for r in rules:
        if r[0] != q or r[2] != m:
            continue
        u = r[1]
        if len(u) <= len(ctx):
            if ctx[:len(u)] == u:
                out.append(('yes', r))
                return out
        elif not complete and ctx == u[:len(ctx)]:
            out.append(('maybe', r))
    return out


def cells(w):
    """A far window (nearest last) as a list, nearest first, cut at the end of the list; and whether it is whole."""
    x = w[::-1]
    return (x.split('_')[0], '_' in x)


def make_far(k, rx):
    return pds.FarDFA(k, rx, lit=True) if rx else pds.Far(k, lit=True)


def pops(far, ds, n):
    """Remove the n nearest cells of each far side in ds (refilling from beyond)."""
    for _ in range(n):
        ds = {d1 for d in ds for (d1, a) in far.pop(d)}
    return ds


def analyse(cfg, k, verbose=False):
    """Worklist over zone entries.  An entry is (zone, state, block word, stack, far sides, tag); the tag is what the
    other zone holds while the head is away (fixed during the run): for a left-zone run the right zone's
    (head cell, far side) as it was left, for a right-zone run the left zone's far side.  Keeping it ties each
    crossing back to the contents that go with it."""
    m = pds.Machine(cfg['tm'])
    mm = m.mirror()
    rulesR, rulesL = cfg['rulesR'], cfg['rulesL']
    farL = make_far(k, cfg.get('left_far'))
    farR = make_far(k, cfg.get('right_far'))
    far_of = {'L': farL, 'R': farR}
    right_first = set()
    for r0 in cfg['right0']:
        for p in regex.prefixes(r0, k + 1, '_'):
            assert isinstance(farR, pds.Far), 'right_far with a DFA: first contents not supported yet'
            right_first.add((p[0], p[1:][::-1]))
    stuck = defaultdict(set)
    halts = set()
    crossings = defaultdict(set)
    # the simulator's stop predicate, where it can be decided here: (zone, block, state, stack regex (head first,
    # toward the block), 'blank' = the far side must be certainly blank, or 'any')
    stops = cfg.get('stops', [])
    nstop = defaultdict(int)
    sdfas = [regex.rev_dfa(st[3]) for st in stops]
    sdfa = product_dfa(sdfas) if sdfas else None
    work = []
    for (z, q, blk, srx, frx, then) in cfg['starts']:
        assert z == 'L', 'starts in the left zone only'
        far = far_of[z]
        if isinstance(far, pds.Far):
            ds = [p[::-1] for p in regex.prefixes(frx, k, '_')] if then != '.' else far.any()
        else:
            assert frx == '' and then == '0', 'a DFA far side starts blank'
            ds = [far.blank()]
        for d in ds:
            for tag in right_first:
                work.append(('L', q, blk, ('rx', srx), d, tag))
    seen = set()
    runs = 0
    while work:
        new = [e for e in set(work) if e not in seen]
        work = []
        seen |= set(new)
        groups = defaultdict(list)
        for e in new:
            groups[(e[0], e[2], e[5])].append(e)
        if verbose:
            print(f'{len(new)} new entries in {len(groups)} groups ({len(seen)} entries so far)', flush=True)
        for (z, blk, tag), es in groups.items():
            runs += 1
            far = far_of[z]
            bystack = defaultdict(list)
            for (_, q, _, stk, d, _) in es:
                bystack[(q, stk)].append(d)
            starts = []
            for (q, stk), ds in bystack.items():
                edges = pds.stack_nfa(regex.stack_edges(stk[1]) if stk[0] == 'rx' else [stk[1]], mark=True,
                                      sdfa=sdfa)
                starts.append((q, sorted(ds), edges))
            mach = m if z == 'R' else mm
            events = defaultdict(set)
            zstops = [(i, st) for i, st in enumerate(stops) if st[0] == z and st[1] == blk]

            def hook(q, bit, marked, sa, d, z=z, blk=blk, zstops=zstops):
                for i, st in zstops:
                    if q == st[2] and sa[i] in sdfas[i][2] and (st[4] != 'empty' or far_of[z].is_empty(d)):
                        events[('stop', i)].add(d)
                        return False
                if z != 'R' or not marked:
                    return True
                if bit == '_':
                    ctx, complete = '', True
                else:
                    ctx, complete = cells(pds.window(d))
                    ctx = bit + ctx
                res = find(rulesL, q, blk, ctx, complete)
                for kind, r in res:
                    events[('crossL', kind, r)].add((bit, d))
                return not (res and res[0][0] == 'yes')

            def exit_hook(q, d, z=z, blk=blk):
                ctx, complete = cells(pds.window(d))
                if z == 'R':
                    events[('stuck', 'R', q)].add(ctx)
                    return None
                res = find(rulesR, q, blk, ctx, complete)
                for kind, r in res:
                    events[('crossR', kind, r, q)].add(d)
                if not res or res[0][0] != 'yes':
                    events[('stuck', 'L', q)].add(ctx)
                return None

            rel, _, h = pds.poststar(mach, k, starts, mark=True, hook=hook, exit_hook=exit_hook, far=far, sdfa=sdfa,
                                     virtual_head=(z == 'R'))
            for (d, q) in h:
                halts.add((z, blk, q))
            for key, vals in events.items():
                if key[0] == 'stop':
                    nstop[key[1]] += len(vals)
                    continue
                if key[0] == 'stuck':
                    stuck[(key[1], blk, key[2])] |= vals
                    continue
                if key[0] == 'crossL':  # right zone -> left zone: head on u, then v^k on its right
                    _, kind, r = key
                    q, u, w, v = r
                    crossings[('L', kind, r)] |= {b + pds.window(d)[::-1] for (b, d) in vals}
                    for (b, d) in vals:
                        d0 = d if b == '_' else farR.push(d, b)  # a head beyond the list's end adds nothing
                        for d1 in pops(farR, {d0}, len(u)):
                            for (d2, hd) in farR.pop(d1):
                                # the left zone is as the last rightward crossing left it: the tag of this run
                                work.append(('L', q, v, ('word', u), tag, (hd, d2)))
                else:  # left zone -> right zone: u then v^k behind the head; the right zone as left (the tag)
                    _, kind, r, q = key
                    _, u, w, v = r
                    crossings[('R', kind, r)] |= {pds.window(d)[::-1] for d in vals}
                    hd, dR = tag
                    for dL in pops(farL, set(vals), len(u)):
                        work.append(('R', q, v, ('word', hd + u), dR, dL))
    return {'stuck': stuck, 'halts': halts, 'crossings': crossings, 'runs': runs, 'entries': len(seen), 'seen': seen,
            'stops': dict(nstop)}


def product_dfa(dfas):
    """The product of complete DFAs (delta, start, accepting) over 0/1: (delta, start) on tuples."""
    start = tuple(d[1] for d in dfas)
    delta = {}
    fr = [start]
    seen = {start}
    while fr:
        x = fr.pop()
        for a in '01':
            y = tuple(dfas[i][0][(x[i], a)] for i in range(len(dfas)))
            delta[(x, a)] = y
            if y not in seen:
                seen.add(y)
                fr.append(y)
    return delta, start


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('machine', choices=sorted(CONFIGS))
    ap.add_argument('--K', type=int, default=8)
    ap.add_argument('--plain', action='store_true', help='ignore the configured far-side expressions')
    a = ap.parse_args()
    cfg = dict(CONFIGS[a.machine])
    if a.plain:
        cfg.pop('left_far', None)
        cfg.pop('right_far', None)
    res = analyse(cfg, a.K, verbose=True)
    print(f"{a.machine} K={a.K}: {res['entries']} zone entries, {res['runs']} pushdown runs, stops {res['stops']}")
    print('crossings used:')
    for key, ctxs in sorted(res['crossings'].items(), key=str):
        print('  ', key[0], key[1], key[2], len(ctxs), 'contexts')
    print('halts reachable in:', sorted(res['halts']) or 'none')
    if res['stuck']:
        print('STUCK reachable:')
        for key, ctxs in sorted(res['stuck'].items(), key=str):
            print('  ', key, sorted(ctxs)[:6], len(ctxs))
    else:
        print('no uncovered meeting reachable')


if __name__ == '__main__':
    main()
