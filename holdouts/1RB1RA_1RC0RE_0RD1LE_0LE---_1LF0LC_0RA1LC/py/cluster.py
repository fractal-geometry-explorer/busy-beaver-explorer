#!/usr/bin/env python3
"""Several fronts at once: a window around the leading front, everything after it on the stack (fronts included),
checked with post* and iterated to a fixpoint.

Model of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (bbchallenge 23160); extends `terrain.py` (one front, walls
only ahead) to any number of fronts.  Tokens: X = `1 3`, W = `1 4`, fronts ('S', word).

*Why a window and a stack.*  A trip changes only what it reaches, and it reaches the part after a front only when
that front lets it through.  Everything from a front on therefore evolves, at the trips that reach it, exactly as
the same word would with nothing but X before it (`onecounter.isolation2`: tokens 3 or more copies of X away do not
matter; the head value c does not change the window either, checked for every window of `terrain.py`).  So every
*cluster* of fronts (fronts within R symbols of each other) together with the R symbols after its last front is
itself a window of this model, at an earlier or later point of its own run.

*The model.*  Control: the window from up to CAP symbols behind the leading front, through every front of its
cluster, to R symbols past the last one.  Stack: the rest of the word, over {X, W, fronts}.  One rule = one trip on
the window (c fixed to 1; it does not matter), then: drop what lies more than CAP behind the leading front, and
pop from the stack until R symbols lie past the last front (a front popped on the way joins the window and starts
a new count).  If the window loses all its fronts (two fronts cancel), pop until the next front.

*The stack language.*  L(Win): any terrain (X, W), and every front only as the start of a *cluster pattern*: the
part of some window in Win from its leading front to its end.  Win starts as the single-front windows of
`terrain.py`; post* from every window of Win on every stack of L(Win) gives the windows reached, Win grows, and
the loop repeats until nothing new appears.  At the fixpoint, post* shows: from every window in Win with any stack
in L(Win), every trip leads to a window in Win, and the stacks left are again in L(Win) (they are suffixes of the
start stacks; patterns on the stack are untouched by the model, which is sound because the model only claims
that each cluster on the stack looks like *some* window of Win, and by the remark above each cluster runs as its
own window).

    python3 cluster.py [R] [CAP]                 # the fixpoint with cluster patterns (does not finish: see below)
    python3 cluster.py --spaced D                # later fronts alone, at least D symbols apart (D = 12: closes)
    python3 cluster.py --validate                # the step against random multi-front words and the real run

Results (24 December 2026, decode/FRONTS-PUSHDOWN.md): with later fronts alone and at least 12 symbols apart
post* closes (57,168 windows, at most two fronts in a window, no halt), but the real run breaks that assumption
(fronts after the leading cluster come within 1 symbol of each other).  The version with cluster patterns did not
finish its first round in 13 minutes (over 5 GB): the language lets clusters follow each other at distance R + 1
without end, and the window keeps absorbing them.
"""
import os
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py', 'pdsexit'))
from stack import pass_map          # noqa: E402
from onecounter import parse        # noqa: E402
import terrain as T                 # noqa: E402
import generic                      # noqa: E402

R = 4
CAP = 4
A0 = B0 = 24
MAXLOCAL = 60


def sym(toks):
    """tokens -> stack symbols: 'X' per copy, 'W', ('S', word)."""
    out = []
    for t in toks:
        if t[0] == 'X':
            out += ['X'] * t[1]
        elif t[0] == 'W':
            out.append('W')
        else:
            out.append(t)
    return out


def untok(symbols):
    toks = []
    for s in symbols:
        if s == 'X':
            if toks and toks[-1][0] == 'X':
                toks[-1] = ('X', toks[-1][1] + 1)
            else:
                toks.append(('X', 1))
        elif s == 'W':
            toks.append(('W',))
        else:
            toks.append(s)
    return toks


def canon(toks):
    """Tokens as `parse` reads their cells back (adjacent fronts become one word)."""
    M = [1, 3] * 2 + T.enc(toks) + [1, 3] * 2
    t = T.tokens(parse(M))
    # strip the two padding X at each end
    t = list(t)
    t[0] = ('X', t[0][1] - 2)
    t[-1] = ('X', t[-1][1] - 2)
    return tuple(x for x in t if x != ('X', 0))


def fronts(toks):
    return [i for i, t in enumerate(toks) if t[0] == 'S']


def after_last(toks):
    f = fronts(toks)
    return len(sym(toks[f[-1] + 1:])) if f else 0


def trip(local):
    """One trip on X^A0 local [marker wall] X^B0; returns the middle tokens or an event string."""
    M = [1, 3] * A0 + T.enc(local) + [1, 4] + [1, 3] * B0
    r = pass_map(1, M)
    if r == 'HALT-BR':
        return 'HALT'
    c2, M2 = r
    toks = T.tokens(parse(M2))
    if not toks or toks[0][0] != 'X' or toks[0][1] < A0 - 8:
        return 'left run touched'
    t = toks[1:]
    for i, x in enumerate(t):
        if x[0] == 'X' and x[1] >= B0 - 8:
            if i == 0 or t[i - 1] != ('W',):
                return 'far run touched'
            return [toks[0]] + t[:i - 1]
    return 'far run touched'


def behind_cut(toks):
    """Drop the tokens more than CAP symbols behind the leading front (toks[0] is the left run)."""
    f = fronts(toks)[0]
    lo, dist = f, 0
    while lo > 0:
        t = toks[lo - 1]
        dist += t[1] if t[0] == 'X' else 1
        if dist > CAP:
            break
        lo -= 1
    if lo == 0:
        return None
    while lo < f and toks[lo][0] == 'X':
        lo += 1
    return toks[lo:]


def rules(p, g):
    kind = p[0]
    if kind == 'fill':
        _, local, need = p
        if need == 0:
            return [(('run', local), (g,))]
        if g == '_':
            loc = canon(list(local) + [('X', need)])
            return [(('run', loc), ('_',))]
        loc = canon(list(local) + untok([g]))
        if len(T.enc(loc)) > MAXLOCAL:
            return [('event', 'window too long: ' + show(loc))]
        return [(('fill', loc, R if isinstance(g, tuple) else need - 1), ())]
    if kind == 'seek':                      # no front in the window: pop until one comes
        _, back = p
        if g == '_':                       # no front anywhere ahead: only walls and X are left
            return [(('done',), ())]
        if isinstance(g, tuple):
            loc = canon(list(back) + [g])
            return [(('fill', loc, R), ())]
        b = sym(list(back)) + [g]
        b = b[-CAP:]
        return [(('seek', canon(untok(b))), ())]
    if kind == 'done':
        return []
    _, local = p                            # 'run'
    r = trip(list(local))
    if isinstance(r, str):
        return [('event', '%s from %s' % (r, show(local)))]
    if not fronts(r):
        back = sym(r[1:])[-CAP:]
        return [(('seek', canon(untok(back))), (g,))]
    loc = behind_cut(r)
    if loc is None:
        return [('event', 'left run touched (behind) from ' + show(local))]
    loc = canon(loc)
    if len(T.enc(loc)) > MAXLOCAL:
        return [('event', 'window too long: ' + show(loc))]
    need = max(0, R - after_last(loc))
    return [(('fill', loc, need), (g,))]


def show(local):
    return T.show(list(local))


# ---- the stack language L(Win) ------------------------------------------------------------------------------
def pattern(local):
    """The part of a window from its leading front on, as stack symbols."""
    f = fronts(local)[0]
    return tuple(sym(list(local[f:])))


def lang_spaced(words, D):
    """Deterministic automaton for terrain, then fronts that stand alone: each front word followed by at least D
    terrain symbols before the next front, then '_' (the bottom, X forever)."""
    edges = []
    for a in ('X', 'W'):
        edges.append(('S', a, 'S'))
    edges.append(('S', '_', 'F'))
    for w in words:
        edges.append(('S', ('S', w), ('g', 0)))
    for i in range(D):
        nxt = ('g', i + 1) if i + 1 < D else 'S'
        for a in ('X', 'W'):
            edges.append((('g', i), a, nxt))
        if i > 0:
            edges.append((('g', i), '_', 'F'))
    edges.append((('g', 0), '_', 'F'))
    return edges


def lang(patterns):
    """Deterministic automaton (edges 'S'..'F') for (terrain | pattern)* then '_': the trie of the patterns with
    terrain loops at the root, determinised."""
    # NFA: root 'r'; trie nodes; the last symbol of a pattern goes back to 'r'
    nfa = defaultdict(set)
    nid = [0]
    trie = {}

    def node(prefix):
        if prefix not in trie:
            nid[0] += 1
            trie[prefix] = ('t', nid[0])
        return trie[prefix]
    for a in ('X', 'W'):
        nfa[('r', a)].add('r')
    for pt in patterns:
        cur = 'r'
        for i, a in enumerate(pt):
            nxt = 'r' if i == len(pt) - 1 else node(pt[:i + 1])
            nfa[(cur, a)].add(nxt)
            cur = nxt
    alpha = defaultdict(set)
    for (s, a) in nfa:
        alpha[s].add(a)
    start = frozenset(['r'])
    ids = {start: 'S'}
    edges = []
    fr = [start]
    while fr:
        S = fr.pop()
        if 'r' in S:
            edges.append((ids[S], '_', 'F'))
        syms = set().union(*[alpha[s] for s in S])
        for a in syms:
            U = frozenset(set().union(*[nfa.get((s, a), set()) for s in S]))
            if U not in ids:
                ids[U] = ('d', len(ids))
                fr.append(U)
            edges.append((ids[S], a, ids[U]))
    return edges


def single_front_windows():
    """The windows of terrain.py (c dropped), at this R and CAP."""
    T.R, T.CAP = R, CAP
    rel, events, runs = T.main()
    assert not events
    return {canon(list(p[2])) for p in runs}


def fixpoint(max_rounds=30, verbose=True):
    win = single_front_windows()
    for rnd in range(max_rounds):
        pats = sorted({pattern(w) for w in win}, key=repr)
        edges = lang(pats)
        starts = [(('run', w), edges) for w in sorted(win, key=repr)]
        rel, events = generic.poststar(rules, starts)
        new = {p[1] for p in generic.reachable_controls(rel) if p[0] == 'run'}
        if verbose:
            print('round %d: %d windows, %d patterns, %d stack-automaton edges -> %d windows reached, %d events'
                  % (rnd, len(win), len(pats), len(edges), len(new | win), len(events)))
        if events:
            return win, rel, events, starts
        if new <= win:
            n, bad = generic.check_closed(rules, starts, rel, sorted({e[1] for e in edges}, key=repr))
            if verbose:
                print('fixpoint; independent check: %d checks, %d failures' % (n, len(bad)))
            return win, rel, events, starts
        win |= new
    return win, rel, {'no fixpoint': 1}, starts




def window_of(toks):
    """The model's window of a concrete word (toks[0] the left run, toks[-1] the far run): behind the leading
    front, its cluster, and R symbols past the last front of the cluster.  None if there is no front."""
    if not fronts(toks[:-1]):
        return None
    b = behind_cut(list(toks[:-1]))
    if b is None:
        return None
    s = sym(b) + ['X'] * (R + 1)              # the far run continues with X
    f = [i for i, x in enumerate(s) if isinstance(x, tuple)]
    last = f[0]
    for i in f[1:]:
        if i - last - 1 < R + 1 and i - last - 1 <= R:
            last = i
        else:
            break
    return canon(untok(s[:last + 1 + R]))


def validate_word(toks, trips, c=1):
    """Run a concrete word; at each trip compare the model's next window with the concrete one.  Returns the
    number of trips checked, or raises AssertionError on a mismatch."""
    n = 0
    for _ in range(trips):
        w = window_of(toks)
        if w is None:
            break
        r = trip(list(w))
        rr = pass_map(c, T.enc(toks))
        assert rr != 'HALT-BR', 'concrete halt'
        assert not isinstance(r, str), ('model event', r, show(w))
        c, M2 = rr
        toks2 = T.tokens(parse(M2))
        far = [i for i, x in enumerate(toks2) if i > 0 and x[0] == 'X' and x[1] >= 100]
        if toks2[0][1] < 30 or not far:
            break
        toks2 = toks2[:far[0] + 1]
        if not fronts(r):
            toks = toks2
            continue
        m = behind_cut(r)
        cb = behind_cut(list(toks2[:-1]))
        fm = sym(canon(m))
        fc = sym(canon(cb)) + ['X'] * (len(fm) + R)
        assert fc[:len(fm)] == fm, ('window', show(w), show(canon(m)), show(canon(cb)))
        n += 1
        toks = toks2
    return n


def validate(n_words=200, trips=300, seed=2, nf=(2, 4)):
    """Random words with several fronts (common phases) and random walls between them."""
    import random
    rnd = random.Random(seed)
    total = 0
    for _ in range(n_words):
        toks = [('X', 60)]
        for k in range(rnd.randint(*nf)):
            toks.append(('S', rnd.choice(['31', '11', '3', '1'])))
            for _ in range(rnd.randint(1, 8)):
                g = rnd.choice([0, 1, 1, 2, 2, 3, 5])
                if g:
                    toks.append(('X', g))
                toks.append(('W',))
            toks.append(('X', rnd.randint(1, 4)))
        toks.append(('X', 200))
        toks = T.tokens(parse(T.enc(toks)))
        try:
            total += validate_word(toks, trips)
        except AssertionError as e:
            if 'concrete halt' in str(e):
                continue                    # junk placements can halt (a 0 front with no X before it)
            raise
    return total


def validate_real(trips=3000, start=2000):
    """The real run from blank tape (stack.py), window by window."""
    from stack import INIT, step
    mode, L, M = INIT[0], list(INIT[1]), list(INIT[2])
    words = []
    while len(words) < start + trips:
        pm = mode
        mode, L, M = step(mode, L, M)
        if mode == 'BR' and pm in ('FL', 'EL'):
            MM = list(M)
            while MM and MM[-1] == 0:
                MM.pop()
            words.append((L[0], MM))
    n = 0
    for (c, MM), (c2, MM2) in zip(words[start:], words[start + 1:]):
        head = T.tokens(parse(MM + [1, 3] * 5))
        head2 = T.tokens(parse(MM2 + [1, 3] * 5))
        if not head or head[0][0] != 'X' or head[0][1] < 6 or not head2 or head2[0][0] != 'X' or head2[0][1] < 6:
            continue                        # a front at the left end (or born there): not modelled here
        toks = T.tokens(parse([1, 3] * 60 + MM + [1, 3] * 200))
        toks2 = T.tokens(parse([1, 3] * 60 + MM2 + [1, 3] * 200))
        w = window_of(toks)
        if w is None:
            continue
        r = trip(list(w))
        assert not isinstance(r, str), ('model event', r, show(w))
        if not fronts(r):
            continue
        fm = sym(canon(behind_cut(r)))
        cb = behind_cut(list(toks2[:-1]))
        if cb is None:
            continue
        fc = sym(canon(cb)) + ['X'] * (len(fm) + R)
        # the real head sits 60 X before; compare only from the leading front on
        i, j = fm.index(next(x for x in fm if isinstance(x, tuple))), fc.index(next(x for x in fc if isinstance(x, tuple)))
        assert fc[j:j + len(fm) - i] == fm[i:], ('real', show(w), show(canon(behind_cut(r))), show(canon(cb)))
        n += 1
    return n


def spaced(D):
    win = single_front_windows()
    words = sorted({t[1] for w in win for t in w if t[0] == 'S'})
    edges = lang_spaced(words, D)
    starts = [(('run', w), edges) for w in sorted(win, key=repr)]
    rel, events = generic.poststar(rules, starts)
    runs = [p[1] for p in generic.reachable_controls(rel) if p[0] == 'run']
    nf = defaultdict(int)
    for w in runs:
        nf[len(fronts(w))] += 1
    print('later fronts alone, >= %d apart: %d windows (by number of fronts: %s), %d events'
          % (D, len(runs), dict(sorted(nf.items())), len(events)))
    for e in sorted(events)[:30]:
        print('  event:', e)
    return runs, events


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    if '--validate' in sys.argv:
        print('random words: %d trips agree' % validate())
        print('real run: %d trips agree' % validate_real(3000, 2000))
    elif '--spaced' in sys.argv:
        spaced(int(args[0]) if args else 12)
    else:
        if args:
            R = int(args[0])
        if len(args) > 1:
            CAP = int(args[1])
        win, rel, events, starts = fixpoint()
        for e in sorted(events)[:30]:
            print('  event:', e)
