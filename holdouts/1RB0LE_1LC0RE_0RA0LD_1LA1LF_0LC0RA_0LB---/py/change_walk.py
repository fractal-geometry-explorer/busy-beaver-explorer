"""The end of a change of stage as a finite automaton that reads the left words, and its Lean proof.

At a change of stage of class D or A (`StageChange.lean`) the head comes back onto the event cell in state D or A.  From
there to the next event it works on the left words and on cells it has written itself.  This script follows that stretch
for left words of any length:

* A node is a state and the known cells from the head on, with the head on the last cell (a 0) of a unit of the left
  words, or on the cell before the first unit; the units beyond and the tape past the known cells are arbitrary.  Known
  cells may hold runs: any number >= c of copies of a block, c <= 2.
* An edge reads the next unit (digit 0, 1, 2, separator, top) and runs to the far end of that unit (a node) or to an event
  (`Ev` of `StageReduction.lean`: state A on a 0, a 0 on the left, `11 (0001)^k 01` on the right).  In state D the edge is
  instead one increment of all the units beyond (`linc_sound`) and the few steps back to the same place.
* A run is crossed in one move by a `cross_r` or `cross_l` instance of `tools/lean/TM/Basic.lean`.
* Each node keeps the shortest known prefix with which none of its edges reads an unknown cell.  If a later node lacks
  cells, the prefix of the node before it is marked too short and the graph is built again, until nothing is missing.

The graph is finite, so every left word leads to an event.  The induction ends because nodes in E, F and A only read units,
and from C an increment (a D node) is entered only through a separator, while increments keep the number of separators.
In two siblings C also leads to F and A.  There the induction is on the separators, then on the length of the first block of
digits: an increment keeps both, or leaves only zero digits up to the top, and on those no D node is met.

usage (from this folder):
  python3 change_walk.py graph [MACHINE]            print the graph
  python3 change_walk.py test N [MACHINE]           compare with N explicit runs on random left words
  python3 change_walk.py lean NAMESPACE [MACHINE]   write lean/Walk.lean (needs lean/WalkBase.lean)
"""
import random
import sys
from collections import deque

DEFAULT = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'
TR = {}
UNITS = {'d0': (0, 1, 0), 'd1': (1, 1, 0), 'd2': (1, 0, 0), 'sep': (1, 0, 1, 0)}   # leftwards, last cell 0
ALL = list(UNITS) + ['top']
# the tape at the first crossing: state, event cell and the known cells after it (crossD_split, newItem_A)
STARTS = {'D2': ('D', (1, 0, 0, 0, 1, 0, 0, 0, 1)), 'D3': ('D', (0, 0, 0, 0, 1, 0, 0, 0, 1)),
          'A': ('A', (1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1))}
THREE = {'1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---'}   # these machines read three zero digits of Q at the start, not two
RUN = (1, 0, 1, 0)   # the block of which runs are formed
CH = 20              # steps per `rfl`


def load(machine):
    TR.clear()
    CACHE.clear()
    if machine in THREE:
        for c in STARTS:
            STARTS[c] = (STARTS[c][0], STARTS[c][1] + (0, 0, 0, 1))
    for i, blk in enumerate(machine.split('_')):
        for r in (0, 1):
            x = blk[3 * r:3 * r + 3]
            if x[0] != '-':
                TR['ABCDEF'[i], r] = (int(x[0]), x[1], x[2])


class Fail(Exception):
    pass


class Rep:
    """v + c copies of a block (v: a variable's name, or None for none), cells in order away from the head."""
    def __init__(s, v, c, pat):
        s.v, s.c, s.pat = v, c, tuple(pat)


def isrep(x):
    return isinstance(x, Rep)


def expose(T):
    """Make T[0] a cell, taking one block off a run (definitional in Lean)."""
    x = T[0]
    if isrep(x):
        if x.c == 0:
            raise Fail
        T[0:1] = list(x.pat) + [Rep(x.v, x.c - 1, x.pat)]


def is_event(L, R):
    """0 on the left and 0 11 (0001)^k 01 on the right, as far as the lemma `ER` can show it."""
    if L[0] != 0 or R[0] != 0:
        return False
    T = list(R)

    def take(n):
        out = []
        for _ in range(n):
            try:
                expose(T)
            except Fail:
                return None
            if T[0] not in (0, 1):
                return None
            out.append(T.pop(0))
        return out
    if take(3) != [0, 1, 1]:
        return False
    while True:
        if isrep(T[0]) and T[0].pat == (0, 0, 0, 1):
            T.pop(0)
            continue
        a = take(2)
        if a is None or a == [0, 1]:
            return a is not None
        if a != [0, 0] or take(2) != [0, 1]:
            return False


def block_r(q, w):
    """Crossing one block w to the right: (steps, block left behind, nearest cell first), or None."""
    c, p, st, n = list(w), 0, q, 0
    while 0 <= p < len(c) and n < 200 and (st, c[p]) in TR:
        c[p], d, st = TR[st, c[p]]
        p += 1 if d == 'R' else -1
        n += 1
    return (n, c[::-1]) if p == len(c) and st == q else None


def block_l(q, w, u):
    """Crossing one block w (nearest cell first) to the left, from the cell u right of it to the same cell and state."""
    c, st, n = list(w)[::-1] + [u], q, 0
    p = len(c) - 1
    while 0 <= p < len(c) and n < 200:
        if n and p == 0 and st == q and c[0] == u:
            return n, c[1:]
        if (st, c[p]) not in TR:
            return None
        c[p], d, st = TR[st, c[p]]
        p += 1 if d == 'R' else -1
        n += 1
    return None


def run(q, L, R, stop):
    """Run to position `stop` (None: only to an event).  Returns (kind, q, L, R, position, moves); a move is
    ('steps', n, q, L, R) with the configuration after it, or ('r' / 'l', block data) for a run crossed."""
    L, R, moves, n = list(L), list(R), [], 0
    pos, off = 0, {}

    def flush():
        nonlocal n
        if n:
            moves.append(('steps', n, q, list(L), list(R)))
        n = 0

    def shift(x, s):
        nonlocal pos
        pos += s * len(x.pat) * x.c
        off[x.v] = off.get(x.v, 0) + s * len(x.pat)
    for it in range(5000):
        if it:
            here = not any(off.values())
            if here and pos == stop:
                flush()
                return 'node', q, L, R, pos, moves
            if q == 'A' and is_event(L, R):
                flush()
                return 'event', q, L, R, pos if here else None, moves
        if isrep(R[0]):
            m = block_r(q, R[0].pat)
            if m:
                flush()
                x = R.pop(0)
                moves.append(('r', x, m, list(L), list(R)))
                L.insert(0, Rep(x.v, x.c, m[1]))
                shift(x, 1)
                continue
            expose(R)
        if isrep(L[0]) and R[0] in (0, 1):
            m = block_l(q, L[0].pat, R[0])
            if m:
                flush()
                x = L.pop(0)
                moves.append(('l', x, m, list(L), list(R)))
                R.insert(1, Rep(x.v, x.c, m[1]))
                shift(x, -1)
                continue
        if R[0] == 'T' or (q, R[0]) not in TR:
            raise Fail
        w, d, q2 = TR[q, R[0]]
        if d == 'L':
            if L[0] == 'U':
                raise Fail
            if L[0] == 'B':
                L.insert(0, 0)
            expose(L)
            R[0] = w
            R.insert(0, L.pop(0))
            pos -= 1
        else:
            R[0] = w
            L.insert(0, R.pop(0))
            pos += 1
        q = q2
        n += 1
        if n == CH:
            flush()
    raise Fail


def collect(T):
    """Copies of RUN next to each other become a run (all of them in front of an existing run, if one follows)."""
    out, i, k = [], 0, len(RUN)
    while i < len(T):
        m = 0
        while tuple(T[i + m * k:i + (m + 1) * k]) == RUN:
            m += 1
        nx = T[i + m * k] if i + m * k < len(T) else None
        if m and isrep(nx) and nx.pat == RUN:
            out.append(Rep(nx.v, nx.c + m, RUN))
            i += m * k + 1
        elif isrep(T[i]):
            # blocks of the same kind already put in front of this run
            x, c = T[i], T[i].c
            while tuple(out[-len(x.pat):]) == x.pat:
                del out[-len(x.pat):]
                c += 1
            out.append(Rep(x.v, c, x.pat))
            i += 1
        elif m >= 2:
            out.append(Rep(None, m, RUN))
            i += m * k
        else:
            out.append(T[i])
            i += 1
    return out


def key(T):
    """a run as (its block, how many copies are certain, at most 2)"""
    return tuple((x.pat, min(x.c, 2)) if isrep(x) else x for x in T)


def context(k):
    """The tokens of a node's known cells: runs get variables n0, n1, ...."""
    out, v = [], 0
    for x in k:
        if isinstance(x, tuple):
            out.append(Rep('n%d' % v, x[1], x[0]))
            v += 1
        else:
            out.append(x)
    return out


def known(R):
    """The longest prefix of a tape that can be a node's known cells."""
    out = []
    for x in R:
        if x == 'T':
            break
        out.append(x)
    return out


CACHE = {}


def carry_a():
    """E1 = 0RA: `linc_sound` (`LInc`) then takes in the two steps E0, C0 after the exit; `RE.back` undoes C0"""
    return TR['E', 1] == (0, 'R', 'A')


def edges(q, k):
    """{unit: run} for a node, or None if some edge reads an unknown cell."""
    if (q, k) not in CACHE:
        R, res = context(k) + ['T'], {}
        try:
            if q == 'D':
                if len(k) < 2 or k[0] != 0 or k[1] not in (0, 1):
                    raise Fail
                res['linc'] = run('E', [0, 'U'], R[1:], -1)
            else:
                for u, c in UNITS.items():
                    res[u] = run(q, list(c) + ['U'], R, -len(c))
                res['top'] = run(q, [1, 'B'], R, None)
        except Fail:
            res = None
        CACHE[q, k] = res
    return CACHE[q, k]


def shortest(q, R, short):
    T = known(collect(R))
    for n in range(1, len(T) + 1):
        k = key(T[:n])
        if (q, k) not in short and edges(q, k):
            return q, k
    return None


def start(cls):
    q, cells = STARTS[cls]
    return run(q, [0, 'U'], list(cells) + ['T'], -1)


def graph():
    """nodes in the order found, and the set of prefixes that are too short"""
    short = set()
    while True:
        nodes, bad = {}, False
        todo = deque((None, start(c)) for c in STARTS)
        while todo:
            par, r = todo.popleft()
            nd = shortest(r[1], r[3], short)
            if nd is None:
                if par is None:
                    raise SystemExit('a start node lacks cells')
                short.add(par)
                bad = True
            elif nd not in nodes:
                nodes[nd] = len(nodes)
                todo.extend((nd, e) for e in edges(*nd).values() if e[0] == 'node')
        if not bad:
            return nodes, short


# --- explicit runs ---

def linc(us):
    u, r = us[0], us[1:]
    if u == 'top':
        return ['d0', 'top']
    if u in ('d0', 'd1'):
        return [{'d0': 'd1', 'd1': 'd2'}[u]] + r
    return ['d0'] + linc(r) if u == 'd2' else ['sep'] + linc(linc(r))


def follow(cls, us, short):
    """The event the graph gives: (its position, or None after a run of unknown length; units left of it)."""
    r = start(cls)
    pos, us = r[4], us + ['top']
    while True:
        q, k = shortest(r[1], r[3], short)
        if q == 'D':
            us, r = linc(us), edges(q, k)['linc']
            continue
        r = edges(q, k)[us[0]]
        if r[0] == 'event':
            return None if r[4] is None else pos + r[4]
        pos += r[4]
        us = us[1:]


def explicit(cls, us, target, limit=10 ** 6):
    """Does the explicit run reach an event at `target` (None: any event)?"""
    q, cells = STARTS[cls]
    L = [0] + [c for u in us for c in UNITS[u]] + [1, 'B']
    R, pos = list(cells) + [0, 0, 0, 1] * 3 + [0, 1, 1, 0, 'T'], 0
    L, R = L[::-1], R[::-1]
    for it in range(limit):
        if it and q == 'A' and (target is None or pos == target) and is_event(L[:-2:-1], R[::-1]):
            return True
        w, d, q = TR[q, R[-1]]
        if d == 'L':
            R[-1] = w
            if L[-1] == 'B':
                L.append(0)
            R.append(L.pop())
            pos -= 1
        else:
            R.pop()
            L.append(w)
            pos += 1
    return False


def test(n):
    nodes, short = graph()
    rng, exact = random.Random(5), 0
    for _ in range(n):
        cls = rng.choice(list(STARTS))
        us = [rng.choice(list(UNITS)) for _ in range(rng.randint(0, 9))]
        t = follow(cls, us, short)
        exact += t is not None
        if not explicit(cls, us, t):
            raise SystemExit('no event at %s: %s %s' % (t, cls, us))
    print('%d random left words: the explicit run reaches the event of the graph (%d compared with its position)' % (n, exact))


# --- Lean ---

def bits(cs):
    return '[' + ', '.join('i' if c else 'o' for c in cs) + ']'


def count(x):
    return str(x.c) if x.v is None else '(%s + %d)' % (x.v, x.c) if x.c else x.v


def tape(T, left='lenc BL us'):
    """A tape as nested `app`, `rep` and its end."""
    out, i = [], 0
    while T[i] not in ('T', 'U', 'B'):
        if isrep(T[i]):
            out.append('rep %s %s' % (count(T[i]), bits(T[i].pat)))
            i += 1
            continue
        j = i
        while T[j] in (0, 1):
            j += 1
        out.append('app ' + bits(T[i:j]))
        i = j
    end = {'T': 'T', 'U': left, 'B': 'blank'}[T[i]]
    if not out:
        return end if ' ' not in end else '(%s)' % end
    s = out[-1] + ' ' + (end if ' ' not in end else '(%s)' % end)
    for x in reversed(out[:-1]):
        s = '%s (%s)' % (x, s)
    return s


def paren(s):
    return s if ' ' not in s or s[0] == '(' else '(%s)' % s


def phase(q):
    return q if q in 'CD' or FINE else 'E'


FINE = False   # one phase per state: needed when a node in C leads to nodes in F and A


def c_leads_out(nodes, short):
    return any(q == 'C' and r[0] == 'node' and shortest(r[1], r[3], short)[0] not in 'CD'
               for q, k in nodes for r in edges(q, k).values())


def variables(k):
    return ''.join(' n%d' % j for j in range(sum(isinstance(x, tuple) for x in k)))


def arguments(R, k):
    """T and the counts with which a node's context is the tape R."""
    T = collect(R)
    ns = [Rep(x.v, x.c - y[1], x.pat) for x, y in zip(T, k) if isinstance(y, tuple)]
    return paren(tape(T[len(k):])) + ''.join(' ' + paren(count(x)) for x in ns)


def moves_lean(moves, left):
    out = []
    for m in moves:
        if m[0] == 'steps':
            out.append('  refine RE.of (t := %d) (c\' := ⟨%s, %s, .%s⟩) rfl ?_' % (m[1], tape(m[3], left), tape(m[4]), m[2]))
        else:
            d, x, (n, v), L, R = m
            u, R = ([], R) if d == 'r' else (R[:1], R[1:])
            out.append('  refine RE.of (cross_%s trans (u := %s) (w := %s) (v := %s) (s := %d) (fun _ _ => rfl) %s %s %s) ?_' % (
                d, bits(u), bits(x.pat), bits(v), n, count(x), paren(tape(L, left)), paren(tape(R))))
    return out


def lean(ns, machine):
    global FINE
    nodes, short = graph()
    FINE = c_leads_out(nodes, short)
    ne = sum(len(edges(*nd)) for nd in nodes)
    o = ['import WalkBase', '', '/-! # The end of a change of stage reads the left words as a finite automaton, for', machine, '',
         'Generated by `py/change_walk.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.',
         '%d nodes, %d edges.  `Ri us`: with the head in node i (its state and known cells) and the units `us` on the left, the' % (len(nodes), ne),
         'run reaches an event, whatever the tape `T` past the known cells is.  One theorem per node and unit read; a D node', 
         'takes an increment of all the units instead.  `walk`: every left word up to a top leads to an event from every node. -/',
         '', 'namespace %s' % ns, 'open TM', 'set_option linter.unusedVariables false', '',
         'local notation "o" => false', 'local notation "i" => true', '']
    for (q, k), j in nodes.items():
        v = variables(k)
        o.append('def R%d (us : List LU) : Prop := ∀ (BL T : Tape)%s, RE ⟨lenc BL us, %s, .%s⟩' % (
            j, ' (%s : Nat)' % v.strip() if v else '', tape(context(k) + ['T']), q))
    for p in 'CDEFA' if FINE else 'CDE':
        o += ['', 'structure All%s (us : List LU) : Prop where' % p] + ['  r%d : R%d us' % (j, j) for (q, k), j in nodes.items() if phase(q) == p]
    o.append('')
    need, apps = {}, {}
    for (q, k), j in nodes.items():
        for u, r in edges(q, k).items():
            intro = '  intro BL T' + variables(k)
            left = 'lenc BL us'
            if r[0] == 'node':
                nd = shortest(r[1], r[3], short)
                need[j, u] = phase(nd[0])
                last = '  exact H.r%d BL %s' % (nodes[nd], arguments(r[3], nd[1]))
            else:
                last = '  ev_tac'
            if u == 'linc':
                left = "lenc BL us'"
                R = context(k) + ['T']
                o.append("theorem e%d_linc {us us' : List LU} {m : Nat} (h : linc m us = some us') (H : AllC us') : R%d us := by" % (j, j))
                if carry_a():
                    assert k[1] == 0 and [m[:3] for m in r[5]] == [('steps', 1, 'C')]
                    o += [intro, "  obtain ⟨t, e⟩ := linc_sound BL m us us' h %s" % paren(tape(R[2:])), '  refine RE.of e (RE.back ?_)', last]
                    assert need[j, u] == 'C'
                    continue
                o += [intro, "  obtain ⟨t, e⟩ := linc_sound BL m us us' h %s %s" % ('i' if k[1] else 'o', paren(tape(R[2:]))), '  refine RE.of e ?_']
                assert need[j, u] == 'C'
            else:
                o.append('theorem e%d_%s {us : List LU} %s: R%d (.%s :: us) := by' % (
                    j, u, '(H : All%s us) ' % need[j, u] if r[0] == 'node' else '', j, u))
                o.append(intro)
            o += moves_lean(r[5], left) + [last]
    o += ['', "theorem allD {us us' : List LU} {m : Nat} (h : linc m us = some us') (H : AllC us') : AllD us :=",
          '  ⟨' + ', '.join('e%d_linc h H' % j for (q, k), j in nodes.items() if q == 'D') + '⟩']
    for p in 'CEFA' if FINE else ():
        for u in ALL:
            js = [j for (q, k), j in nodes.items() if q == p]
            used = [x for x in 'CDEFA' if x in {need[j, u] for j in js if (j, u) in need}]
            assert u != 'd0' or p not in 'CF' or set(used) <= {'C', 'F'}, (p, used)
            o += ['', 'theorem all%s_%s (us : List LU) %s: All%s (.%s :: us) :=' % (p, u, ''.join('(H%s : All%s us) ' % (x, x) for x in used), p, u),
                  '  ⟨' + ', '.join('e%d_%s%s' % (j, u, ' H' + need[j, u] if (j, u) in need else '') for j in js) + '⟩']
            apps[p, u] = 'all%s_%s r%s' % (p, u, ''.join(' ' + ('hD' if x == 'D' else 'h.%s' % x.lower()) for x in used))
    for p in () if FINE else 'CE':
        for u in ALL:
            js = [j for (q, k), j in nodes.items() if phase(q) == p]
            used = sorted({need[j, u] for j in js if (j, u) in need})
            assert p == 'E' or used == {'sep': ['D'], 'top': []}.get(u, ['C']), (p, u, used)
            assert 'C' not in used or p == 'C'
            hyp = '' if u == 'top' else '(HC : AllC us) ' if used == ['C'] else '(HD : AllD us) ' if p == 'C' else '(HD : AllD us) (HE : AllE us) '
            o += ['', 'theorem all%s_%s (us : List LU) %s: All%s (.%s :: us) :=' % (p, u, hyp, p, u),
                  '  ⟨' + ', '.join('e%d_%s%s' % (j, u, ' H' + need[j, u] if (j, u) in need else '') for j in js) + '⟩']
    z = ', o, o, o, i' if machine in THREE else ''
    tail = TAIL
    if FINE:
        tail = TAIL_FINE + TAIL[TAIL.index('/-- After the first crossing of class D, a = 2'):]
        for u in ALL:
            tail = tail.replace('@%s@' % u, ', '.join(apps[p, u] for p in 'CEFA'))
        for p in 'CF':
            tail = tail.replace('@z%s@' % p, apps[p, 'd0'].replace('h.c', 'ih.1').replace('h.f', 'ih.2'))
    o += ['', tail.replace('o, o, o, i] T', 'o, o, o, i' + z + '] T') % tuple('%s.r%d BL %s' % ('(all_N us g).%s' % nd[0].lower() if FINE else '(all_E us g)', nodes[nd], arguments(r[3], nd[1])) for r in map(start, STARTS)
                           for nd in [shortest(r[1], r[3], short)]), 'end %s' % ns]
    return '\n'.join(o)


TAIL = '''theorem all_C : ∀ (s : Nat) (us : List LU), Good us → seps us = s → AllC us := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s IH =>
    intro us
    induction us with
    | nil => intro g; exact absurd g id
    | cons u r ihr =>
      intro g hs
      cases u with
      | d0 => exact allC_d0 r (ihr g hs)
      | d1 => exact allC_d1 r (ihr g hs)
      | d2 => exact allC_d2 r (ihr g hs)
      | top => exact allC_top r
      | rest => exact absurd g id
      | sep =>
        have hs' : seps r + 1 = s := hs
        obtain ⟨m, v, h, gv, sv⟩ := linc_total _ r g rfl
        exact allC_sep r (allD h (IH (seps r) (by omega) v gv sv))

theorem all_D {us : List LU} (g : Good us) : AllD us := by
  obtain ⟨m, v, h, gv, _⟩ := linc_total _ us g rfl
  exact allD h (all_C _ v gv rfl)

theorem all_E : ∀ (us : List LU), Good us → AllE us
  | .top :: r, _ => allE_top r
  | .d0 :: r, g => allE_d0 r (all_D (us := r) g) (all_E r g)
  | .d1 :: r, g => allE_d1 r (all_D (us := r) g) (all_E r g)
  | .d2 :: r, g => allE_d2 r (all_D (us := r) g) (all_E r g)
  | .sep :: r, g => allE_sep r (all_D (us := r) g) (all_E r g)
  | [], g => absurd g id
  | .rest :: _, g => absurd g id

/-- After the first crossing of class D, a = 2, every left word leads to an event. -/
theorem walk_D2 {us : List LU} (g : Good us) (BL T : Tape) :
    RE ⟨cons o (lenc BL us), cons i (app [o, o, o, i, o, o, o, i] T), .D⟩ :=
  RE.of (t := 1) rfl (%s)

/-- After the first crossing of class D, a = 3. -/
theorem walk_D3 {us : List LU} (g : Good us) (BL T : Tape) :
    RE ⟨cons o (lenc BL us), cons o (app [o, o, o, i, o, o, o, i] T), .D⟩ :=
  RE.of (t := 1) rfl (%s)

/-- After the first crossing of class A. -/
theorem walk_A {us : List LU} (g : Good us) (BL T : Tape) :
    RE ⟨cons o (lenc BL us), cons i (app [i, o, i, i, o, o, o, i, o, o, o, i] T), .A⟩ :=
  RE.of (t := 1) rfl (%s)
'''


TAIL_FINE = '''/-- Everything but the nodes in state D. -/
structure AllN (us : List LU) : Prop where
  c : AllC us
  e : AllE us
  f : AllF us
  a : AllA us

/-- Zero digits up to the top: no node in D is needed. -/
theorem zeros_CF {us : List LU} (z : Zeros us) : AllC us ∧ AllF us := by
  induction z with
  | top r => exact ⟨allC_top r, allF_top r⟩
  | @d0 r _ ih => exact ⟨@zC@, @zF@⟩

/-- A node in D: the increment keeps the separators and the length of the first block of digits, or leaves zeros only. -/
theorem to_D {s n : Nat} (H : ∀ us, Good us → seps us = s → blk us = n → AllN us) (us : List LU) (g : Good us)
    (hs : seps us = s) (hn : blk us = n) : AllD us := by
  obtain ⟨m, v, h, gv, sv, bv⟩ := linc_blk us g
  cases bv with
  | inl b => exact allD h (H v gv (sv.trans hs) (b.trans hn)).c
  | inr z => exact allD h (zeros_CF z).1

theorem all_sn : ∀ (s n : Nat) (us : List LU), Good us → seps us = s → blk us = n → AllN us := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s IH =>
    intro n
    induction n with
    | zero =>
      intro us g hs hn
      match us with
      | [] => exact absurd g id
      | .rest :: _ => exact absurd g id
      | .d0 :: _ => exact absurd hn (Nat.succ_ne_zero _)
      | .d1 :: _ => exact absurd hn (Nat.succ_ne_zero _)
      | .d2 :: _ => exact absurd hn (Nat.succ_ne_zero _)
      | .top :: r => exact ⟨@top@⟩
      | .sep :: r =>
        have hs' : seps r + 1 = s := hs
        have h := IH (seps r) (by omega) _ r g rfl rfl
        have hD := to_D (IH (seps r) (by omega) (blk r)) r g rfl rfl
        exact ⟨@sep@⟩
    | succ n ihn =>
      intro us g hs hn
      match us with
      | [] => exact absurd g id
      | .rest :: _ => exact absurd g id
      | .top :: _ => exact absurd hn.symm (Nat.succ_ne_zero _)
      | .sep :: _ => exact absurd hn.symm (Nat.succ_ne_zero _)
      | .d0 :: r =>
        have h := ihn r g hs (Nat.succ.inj hn)
        have hD := to_D ihn r g hs (Nat.succ.inj hn)
        exact ⟨@d0@⟩
      | .d1 :: r =>
        have h := ihn r g hs (Nat.succ.inj hn)
        have hD := to_D ihn r g hs (Nat.succ.inj hn)
        exact ⟨@d1@⟩
      | .d2 :: r =>
        have h := ihn r g hs (Nat.succ.inj hn)
        have hD := to_D ihn r g hs (Nat.succ.inj hn)
        exact ⟨@d2@⟩

theorem all_N (us : List LU) (g : Good us) : AllN us := all_sn _ _ us g rfl rfl

'''


def show(k):
    return ''.join('(%s)^%d+' % (''.join(map(str, x[0])), x[1]) if isinstance(x, tuple) else str(x) for x in k)


def main(a):
    if not a or a[0] not in ('graph', 'test', 'lean') or a[0] != 'graph' and len(a) < 2:
        raise SystemExit(__doc__)
    rest = a[1:] if a[0] == 'graph' else a[2:]
    machine = rest[0] if rest else DEFAULT
    load(machine)
    if a[0] == 'test':
        test(int(a[1]))
    elif a[0] == 'lean':
        print(lean(a[1], machine))
    else:
        nodes, short = graph()
        for (q, k), j in nodes.items():
            print('%d: %s %s' % (j, q, show(k)))
            for u, r in edges(q, k).items():
                print('   %-4s -> %s' % (u, 'event at %s' % ('%+d' % r[4] if r[4] is not None else '(after a run)')
                                         if r[0] == 'event' else nodes[shortest(r[1], r[3], short)]))
        print('%d nodes, %d edges' % (len(nodes), sum(len(edges(*nd)) for nd in nodes)))


if __name__ == '__main__':
    main(sys.argv[1:])
