"""Side languages of 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB for tools/c/dfa_ctl.cpp.

python3 sidelangs.py TAILS.txt OUTDIR

Environment: M (exact run counters, default 24), BLOCKMIN and BLOCKPAR=even|odd (the big block), MC (coupled
length counter of the middle regions; 0 = off), LEFTWORDS / RIGHTWORDS (measured end-zone words, data/endzone_*),
RCONT=1 (allow R-form after a right end-zone word). Also writes left.names / right.names (NFA states per DFA state).
Last run (see holdouts/recent-proofs/followup/fuzzscreen.md, fifth follow-up):
  RIGHTWORDS=../data/endzone_right_words.txt LEFTWORDS=../data/endzone_left_words.txt MC=40 BLOCKMIN=24 \
  BLOCKPAR=even M=24 python3 sidelangs.py ../data/rightend_endings.txt /tmp/dfa8

Both automata read a side from the far end towards the head, the blank tape first. All live states accept.

RIGHT (read right to left): blank 0s; then one ending from TAILS.txt (each line: the end tail without its leading run
of 1s, as written left to right). An ending that starts with 00 follows R-form directly; one that starts with 01
follows a run of 1s of even length; the empty ending is a last run 1 or 11. Then R-form: single 0s between runs of 1s
of odd length. The run next to the window may be incomplete.

LEFT (read left to right): blank 0s; the big block of 1s (any length); then L-form: runs of 0s of odd length and runs
of 1s of odd length at least 3. The run next to the window may be incomplete.
"""
import sys, os


def determinize(nfa, start, alphabet=(0, 1)):
    """nfa: dict state -> {symbol: set(states)}. Returns (table, start_id) with table[i] = [next0, next1] (-1 dead)."""
    ids = {}; table = []
    s0 = frozenset([start]); ids[s0] = 0; table.append(None); todo = [s0]
    while todo:
        S = todo.pop()
        row = []
        for c in alphabet:
            T = frozenset(t for s in S for t in nfa.get(s, {}).get(c, ()))
            if not T: row.append(-1); continue
            if T not in ids: ids[T] = len(table); table.append(None); todo.append(T)
            row.append(ids[T])
        table[ids[S]] = row
    determinize.names = {v: sorted(map(str, k)) for k, v in ids.items()}
    return table, 0


def add(nfa, s, c, t):
    nfa.setdefault(s, {}).setdefault(c, set()).add(t)


M = int(os.environ.get("M", "24"))
RIGHTWORDS = os.environ.get("RIGHTWORDS")
RCONT = os.environ.get("RCONT") == "1"
CAPS = None
CAPDEF = 0
if os.environ.get("CAPS"):
    CAPS = {}
    for l in open(os.environ["CAPS"]):
        p = l.split()
        if len(p) == 2: CAPS[p[0]] = int(p[1]) + int(os.environ.get("CAPMARGIN", "0"))
    CAPDEF = max(CAPS.values())


def right_nfa(tails):
    """tails: list of (ending, j) classes as measured: an ending that starts with 00 follows an R-form run directly;
    one that starts with 01 follows a run of 1s of even length; the empty ending is the end run itself (11 or 1)."""
    nfa = {}
    add(nfa, 'Z', 0, 'Z')
    for i, tail in enumerate(tails):
        r = tail[::-1]
        if tail == '':
            # the end run itself: 11 or 1 (then a single 0 and R-form)
            z = 'Z1' if CAPS is None else ('PZ', CAPDEF)
            add(nfa, 'Z', 1, ('e', 1)); add(nfa, ('e', 1), 0, z); add(nfa, ('e', 1), 1, ('e', 2)); add(nfa, ('e', 2), 0, z)
            continue
        cap = CAPS.get(tail, CAPDEF) if CAPS is not None else None
        after = ('Z1' if tail.startswith('00') else 'V0') if cap is None else (('PZ', cap) if tail.startswith('00') else ('PV0', cap))
        if cap is not None and tail.startswith('01'):
            add(nfa, ('PV0', cap), 1, ('PV1', cap)); add(nfa, ('PV1', cap), 1, ('PV2', cap)); add(nfa, ('PV2', cap), 1, ('PV1', cap))
            add(nfa, ('PV2', cap), 0, ('PZ', cap))
        prev = 'Z'
        for j, ch in enumerate(r):
            nxt = after if j == len(r) - 1 else ('w', i, j)
            add(nfa, prev, int(ch), nxt)
            prev = nxt
    # V: a run of 1s of even length >= 2, then a single 0
    add(nfa, 'V0', 1, 'V1'); add(nfa, 'V1', 1, 'V2'); add(nfa, 'V2', 1, 'V1'); add(nfa, 'V2', 0, 'Z1')
    # R-form: Z1 just read a single 0; then a 1-run counted exactly up to M (saturating with parity); it may end
    # (with a single 0) only at odd length
    run(nfa, 'Z1', 'Z1', 'R', M, odd=True, minlen=1)
    if CAPS is not None:
        # right after the tail: at most `cap` 1-runs of length 1 in a row, then ordinary R-form
        for k in range(0, CAPDEF + 1):
            add(nfa, ('PZ', k), 1, ('P1', k))
            if k >= 1: add(nfa, ('P1', k), 0, ('PZ', k - 1))
            add(nfa, ('P1', k), 1, ('R', 2))
    if RIGHTWORDS:
        # end-zone words: measured right sides (read from the far right) that leave tail+R-form while the head works
        # near the right end. Any prefix may be followed by R-form; after a 1 the current run may have any length.
        for w in (l.strip().lstrip('0') for l in open(RIGHTWORDS)):
            prev = 'Z'
            for j, ch in enumerate(w):
                nxt = ('T', w[:j + 1]); add(nfa, prev, int(ch), nxt); prev = nxt
                if RCONT and ch == '0': add(nfa, nxt, 1, ('R', 1))
                elif RCONT: add(nfa, nxt, 1, 'RA'); add(nfa, nxt, 0, 'Z1')
        add(nfa, 'RA', 1, 'RA'); add(nfa, 'RA', 0, 'Z1')
    return nfa


def run(nfa, frm, to, tag, M, odd=None, minlen=1):
    """1-run from state frm, counted exactly up to M then by parity; ends on a 0 into state `to`."""
    prev = frm
    for j in range(1, M):
        st = (tag, j); add(nfa, prev, 1, st); prev = st
        if j >= minlen and (odd is None or (j % 2 == 1) == odd): add(nfa, st, 0, to)
    for p in (0, 1):
        pass
    sat = lambda p: (tag, 'sat', p)
    add(nfa, prev, 1, sat(M % 2)); add(nfa, sat(0), 1, sat(1)); add(nfa, sat(1), 1, sat(0))
    for p in (0, 1):
        if M >= minlen and (odd is None or (p == 1) == odd): add(nfa, sat(p), 0, to)


BLOCKMIN = int(os.environ.get("BLOCKMIN", "1"))
BLOCKODD = {"odd": True, "even": False}.get(os.environ.get("BLOCKPAR", ""), None)


LEFTWORDS = os.environ.get("LEFTWORDS")


def left_nfa():
    nfa = {}
    add(nfa, 'B', 0, 'B')
    run(nfa, 'B', 'Zo', 'BB', M, odd=BLOCKODD, minlen=BLOCKMIN)
    add(nfa, 'Zo', 0, 'Ze')
    add(nfa, 'Ze', 0, 'Zo')
    run(nfa, 'Zo', 'Zo', 'L', M, odd=True, minlen=3)
    if LEFTWORDS:
        # end-zone words: measured left sides that leave L-form near the head (the right-end tail seen from its left,
        # while the head works at the right end). Each may start from any L-form state.
        words = [l.strip() for l in open(LEFTWORDS) if l.strip()]
        froms = [st for st in list(nfa) if lregion(st)]
        for w in words:
            for f in froms: add(nfa, f, int(w[0]), ('S', w[:1]))
            for j in range(1, len(w)): add(nfa, ('S', w[:j]), int(w[j]), ('S', w[:j + 1]))
    return nfa


MC = int(os.environ.get("MC", "0"))


def counted(nfa, start, region, mc):
    """Pair each state of the middle region (R-form on the right, L-form on the left) with the number of cells read
    inside the region, saturating at mc. This couples the two sides: a pop decreases one counter by one exactly
    (below mc) and the push increases the other, so the block and the end tail can never both come near the head."""
    if mc <= 0: return nfa, start
    out = {}; s0 = (start, 0); todo = [s0]; seen = {s0}
    while todo:
        st, n = todo.pop()
        for c, ts in nfa.get(st, {}).items():
            for t in ts:
                m = min(mc, n + 1) if region(t) else 0
                nt = (t, m); add(out, (st, n), c, nt)
                if nt not in seen: seen.add(nt); todo.append(nt)
    return out, s0


def rregion(s):
    return s in ('Z1', 'V0', 'V1', 'V2', 'RA') or (isinstance(s, tuple) and s[0] in ('R', 'PZ', 'P1', 'PV0', 'PV1', 'PV2'))


def lregion(s):
    return s in ('Zo', 'Ze') or (isinstance(s, tuple) and s[0] in ('L', 'S'))


def write(table, start, fn):
    with open(fn, 'w') as f:
        f.write('%d %d\n' % (len(table), start))
        for a, b in table: f.write('%d %d\n' % (a, b))


if __name__ == '__main__':
    tails = sorted(set(l.split()[0] if l.split() else '' for l in open(sys.argv[1])))
    out = sys.argv[2]; os.makedirs(out, exist_ok=True)
    t, s = determinize(*counted(right_nfa(tails), 'Z', rregion, MC)); write(t, s, os.path.join(out, 'right.dfa'))
    with open(os.path.join(out, 'right.names'), 'w') as f:
        for i in range(len(t)): f.write('%d %s\n' % (i, ' '.join(determinize.names[i])))
    t2, s2 = determinize(*counted(left_nfa(), 'B', lregion, MC)); write(t2, s2, os.path.join(out, 'left.dfa'))
    with open(os.path.join(out, 'left.names'), 'w') as f:
        for i in range(len(t2)): f.write('%d %s\n' % (i, ' '.join(determinize.names[i])))
    print('tails', len(tails), 'right states', len(t), 'left states', len(t2))
