"""What a change of stage hands on, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- after about 10^128 events.

Inside a stage every event follows the chain law of Stage.lean (`chain_event`): with Z empty the event sends one unit
into the first item, a unit is three increments of Q, a wrap of Q is three increments of P, and a wrap of P sends a
unit into the next item.  A stage ends at the event where a carry leaves R, the last word.  This script follows those
events (the changes of stage) cell by cell and checks them against the rule below.

**What happens.**  The change of stage is a single event (about 8,000 to 12,000 steps here).  The unit cascade reaches
the blank tape after R in state B or E and comes back in state C: R is all ones, so the a/z stream of R and the blank
is in the even case (`vb_even` in Stream.lean).  That return in C (the *C-wave*) runs back left through every item to
the event cell.

**The rule (trusted, checked here).**  At the moment the carry leaves R, every item k is in the middle of one unit:
the unit's a-th increment of Q (a = 1, 2, 3) wrapped and sent three increments into P, and the b-th of those (b = 1, 2,
3) wrapped P and sent the unit on (for the last item: the carry out of R).  `phases` computes (a, b) for every item by
running the chain law.  After the event:

- the cells `11` that start item k have moved by one token: 2 cells right if a = 1, 2 cells left if a >= 2;
- the cells `01` between Q and P of item k have moved 2 cells right if b = 1, 2 cells left if b >= 2;
- so the widths change by at most one digit, and every word is rewritten: Q gets 2 if a >= 2 and 0 if a = 1, P gets
  2 if b >= 2 and 0 if b = 1, with the carries of the chain law (a word that wraps sends 3 to the next word); R keeps
  its width and only its top digit is 1.

The grammar reads the same tape at a one-cell shift (a Q word is a P word one cell to the left, and the other way
round), so when the event cell moves by an odd number of cells the same tape is read with Q and P swapped; the rule
is checked on the cells, not on a reading.

The rule covers item 0 (the first item after the event cell) too: its `11` and `01` move the same way and its carry
goes into item 1, but its cells are not compared here, because what is left of it belongs to the new event cell.  A
word may become empty (width 0) after the change; the rule still holds there.

Not covered yet, and counted apart: a word that is empty before the change (there widths can become negative and two
items merge, as the half-digit item of Junction.lean does), item 0 with a word that becomes empty, the changes where
the head goes past the end of R before it comes back, those where the new event cell lies in item 1, the left side and
the new event cell, and changes of stage with Z not empty.

Result (`check 150`): 186 changes of stage with Z empty; the rule covers 116 and all 116 match it cell by cell; set
apart 65 at an empty word, 4 where the head goes past R, 1 where the new event cell lies in item 1.

**After the C-wave (`transient`).**  When the C-wave has left item 1 for the last time, what is left of the change is
local: the head works on item 0 and on the left words next to the event cell, and never more than 77 cells left of
it, until the first event at the new event cell.  There Z is empty and the first item starts on the next cell (`11`),
in all 186 changes of stage with Z empty.  The head crosses into the event cell from the right in a few patterns of
states (D C D C D, A, E C E C, A A, ...).  The halting state F is entered 1,381 times in these changes and always on a 0.

**The new first item (`transient`, `rules`).**  Which rule applies depends on the state in which the head first
crosses into the event cell from the right after the C-wave:

- E (36 changes): the event ends as an ordinary one.  The event cell stays, the left words get exactly one
  increment (`linc`), and item 0 keeps its widths with Q = 3 - a and P = 3 - b, as if the unit had gone on in item 0
  alone and its carry into item 1 had been dropped.  26 of 26 where the P of item 0 and the Q of item 1 are not
  empty (10 at such an empty word are set apart).
- D (a >= 2) with the event cell 2 cells left, and A (a = 1) with it 2 cells right: item 0 is rewritten as an item
  of the C-wave (its `11` moved 2 cells, Q = 2 or 0, P = 2 if b >= 2 and 0 if b = 1).  37 of 37 and 21 of 21.
- D with the event cell 6 cells left (d0 <= 1), and A with it 9 cells left (d0 >= 1 and d1 <= 1; d0, d1, d2 are the
  left digits nearest the event cell): item 0 takes in the two or three nearest left digits.  The left units past
  them get `linc` once (twice in one carry case), and item 0's Q and P are set by those digits, and at D -6 by a and
  b (`rule_d6`, `rule_a9`).  Whether D moves -2 or -6 and A moves +2 or -9 is decided by d0 and d1 alone: D -2 iff
  d0 = 2; A -9 iff d0 >= 1 and d1 <= 1, else A +2 (when the Q of item 0 has at least 4 digits).
- At D -6 with a = 2 and d0, d1 = 0, 1, and at A -9 with d0, d1, d2 = 1, 0, 1, both words of the new item 0 are empty.
- Open: the left words after D -2 and A +2 (the left is read again 2 cells off its old alignment and stops parsing
  after a unit or two); an item 0 whose Q has 2 or 3 digits (A or no crossing, with the event cell moved 9, 20, 27
  or -20 cells); a separator among the nearest left units (with the former, 25 D, 28 A and 1 other change of the
  186); and empty words.

Result (`transient 150`): 186 changes of stage with Z empty (with or without empty words); farthest left -77; Z
empty and `11` right of the new event cell in 186 of 186; F on a 1: 0 of 1,381; rules: E 26, D -2 37, A +2 21,
D -6 25 (and 4 with item 0 empty), A -9 9: 118 changes match, none differs.

**The sweep (`sweep`).**  `build` writes a reading on a fresh tape (blank right of the last item); run from there,
the change of stage reproduces 180 of the 186 changes exactly (new event cell and the whole new reading; the other 6
go elsewhere because the real tape is not blank right of the last item).  `sweep 150` runs each of the 87 distinct
changes whose three nearest left units are digits with all 27 choices of those digits: 2,349 changes, F never on a 1,
no change differs from its rule (E 297, D -2 369, D -6 684, A +2 285, A -9 242, 76 with item 0 empty, 135 E at an
empty word set apart, and 261 A or None at a Q of item 0 of 2 or 3 digits not covered).

**The left words afterwards (`settle`).**  `settle 150` reruns each of `sweep`'s 2,349 changes and follows it for
200 events at the new event cell.  No run halts, and every event that is off the stage law is either the next change of
stage (a carry out of R, 80) or a carry into the one place where the left words do not read as units.  That place is
always a single cell, the *junction* (a 0 or a 1), with units at the new alignment on its right and the old units on
its left (a digit 2 followed by a junction 1 is read as a separator).  A junction 0 always comes before a digit 0.  A
junction followed by a digit d takes d + 1 increments and becomes a separator with that digit, and the rest of the
carry goes on through the separator (doubled): 183 of 183 at a junction 0 and 4 of 4 at a junction 1 with d <= 1.  A
junction 1 before a separator heals (16) or moves left onto a suffix of the old units (11); before a digit 2 it heals
(2) or moves left (9).

**On the real run (`junctions`).**  The rebuilt tapes are the real ones cell by cell left of the new event cell,
junctions included.  `junctions 300` follows 300 stages with the jumps of the law (looking for each new event cell on
a copy, since the search runs the tape on) and checks every carry into a junction: 41 of 41 at a junction 0 and 11 of
14 at a junction 1 before a digit 0 or 1 follow the separator law; 3 at a junction 1 just after a separator differ
(open); before a separator a junction 1 healed 8 times and moved left 13 times, before a digit 2 it moved left 7 times.

usage (from the repository root):
  python3 .../py/stage_change.py check STAGES     follows STAGES stages from about 10^128 events and checks every
                                                  change of stage with Z empty against the rule, cell by cell
  python3 .../py/stage_change.py transient STAGES what the head does after the C-wave, at every change of stage
                                                  with Z empty
  python3 .../py/stage_change.py sweep STAGES     transient, then those changes again on a fresh tape with all
                                                  27 choices of the three nearest left digits
  python3 .../py/stage_change.py settle STAGES    the same changes, each followed by 200 events at the new event
                                                  cell: the events off the stage law and the junction law
  python3 .../py/stage_change.py junctions STAGES every carry into a junction of the left words in STAGES stages
                                                  of the real run
"""
import sys

from latestage import copy_sim, longest, reach_stage
from stage_law import (A, LW, M, QW, PW, ZW, evNext, find_event_cell, incB, jump, law, linc, next_event, read,
                       read_j, write)
from wordchain import Sim, ptab


def val(w):
    return sum(d << i for i, d in enumerate(w))


class _Over(Exception):
    pass


def phases(items):
    """(a, b) for every item at the event where the carry leaves R, by the chain law; None if no carry leaves R."""
    items = [(list(q), list(p)) for q, p in items]
    st = [None] * len(items)

    def unit(k):
        for a in range(1, 4):
            q, p = items[k]
            q, c = incB(q)
            items[k] = (q, p)
            if c:
                for b in range(1, 4):
                    q, p = items[k]
                    p, c2 = incB(p)
                    items[k] = (q, p)
                    if c2:
                        st[k] = (a, b)
                        if k + 1 == len(items):
                            raise _Over()
                        unit(k + 1)
    try:
        unit(0)
    except _Over:
        return st
    return None


def separators(e, ev):
    """For every item: the cell of its `11`, the cell of its `01`, and its words."""
    us, z, its, l = ev
    j = e + 1 + 4 * len(z)
    out = []
    for q, p in its + [l]:
        out.append((j, j + 2 + 4 * len(q), q, p))
        j += 6 + 4 * len(q) + 4 * len(p)
    return out


def predict(e, ev):
    """The cells of items 1, 2, ... and R after the change of stage, by the rule; (None, why) where it does not apply."""
    its = ev[2] + [ev[3]]
    st = phases(its)
    if st is None:
        return None, 'no carry leaves R'
    if any(not q or not p for q, p in its[:-1]):
        return None, 'an empty word'
    sep = separators(e, ev)
    m = len(its)
    s = [(2 if st[k][0] == 1 else -2) for k in range(m)]
    c = [(2 if st[k][1] == 1 else -2) for k in range(m)]
    words = []
    for k in range(m):
        s0, c0 = sep[k][0] + s[k], sep[k][1] + c[k]
        qw = (c0 - s0 - 2) // 4
        pw = (sep[k + 1][0] + s[k + 1] - c0 - 4) // 4 if k + 1 < m else len(its[k][1])
        if min(qw, pw) < (1 if k == 0 else 0):
            return None, 'an empty word'
        words.append((s0, qw, 2 if st[k][0] >= 2 else 0, c0, pw, 2 if st[k][1] >= 2 else 0))
    flat = []
    for w in words:
        flat += [(w[1], w[2]), (w[4], w[5])]
    vals, carry = [], 0
    for width, add in flat:
        v = add + carry
        carry = 3 * (v >> width)
        vals.append(v & ((1 << width) - 1))
    if flat[-1][0]:
        vals[-1] |= 1 << (flat[-1][0] - 1)
    cells = {}
    for k, (s0, qw, _, c0, pw, _) in enumerate(words):
        if k == 0:
            continue
        qv, pv = vals[2 * k], vals[2 * k + 1]
        cells[s0] = cells[s0 + 1] = 1
        for i in range(qw):
            for j, b in enumerate(QW[(qv >> i) & 1]):
                cells[s0 + 2 + 4 * i + j] = b
        cells[c0], cells[c0 + 1] = 0, 1
        for i in range(pw):
            for j, b in enumerate(PW[(pv >> i) & 1]):
                cells[c0 + 2 + 4 * i + j] = b
        if k + 1 < m:
            cells[c0 + 2 + 4 * pw], cells[c0 + 3 + 4 * pw] = 1, 0
    return cells, None


def check(stages):
    tr = ptab(M)
    s, cell, events, e0 = reach_stage(tr)
    print('%s: about 10^%d events from blank tape (defects.py)' % (M, len(str(events)) - 1))
    e, stage = None, 0
    tally = {'match': 0, 'differ': 0}
    while stage < stages:
        ep = e
        e = find_event_cell(s, e)
        if e is None:
            print('no event cell found')
            break
        if e != ep:
            stage += 1
        while True:
            ev, r = next_event(s, e)
            if ev != 'event':
                print(ev)
                return
            if law(r) is None:
                if evNext(r[1], r[2], r[3]) is None and not r[1] and read_j(s, e) is None:
                    cells, why = predict(e, r)
                    if cells is None:
                        tally[why] = tally.get(why, 0) + 1
                    else:
                        c = copy_sim(s)
                        v = find_event_cell(copy_sim(c), e)
                        t, steps, out, end = c.t, 0, False, max(cells)
                        while steps < 200000:     # the change of stage, cell by cell, to the first event at the new cell
                            y = c.tr[(c.st, t[c.p])]
                            t[c.p] = y[0]
                            c.p += y[1]
                            c.st = y[2]
                            steps += 1
                            out = out or c.p > end
                            if c.st == A and t[c.p] == 0 and c.p == v and read(c, v) is not None:
                                break
                        if out:      # the head went past the end of R: not covered by the rule
                            tally['the head goes past R'] = tally.get('the head goes past R', 0) + 1
                        elif v > separators(e, r)[1][0]:      # the new event cell lies in item 1
                            tally['the new event cell lies in item 1'] = tally.get('the new event cell lies in item 1', 0) + 1
                        else:
                            ok = all(t[p] == b for p, b in cells.items())
                            tally['match' if ok else 'differ'] += 1
                break
            j = longest(lambda x: jump(r, x))
            if j > 1:
                write(s, e, jump(r, j - 1))
        sys.stdout.flush()
    print('%d stages; changes of stage with Z empty: %s' % (stage, ', '.join('%s %d' % kv for kv in tally.items())))


def rules(r, rv, shift, first):
    """Checks the new stage's reading rv (at the new event cell, `shift` cells from the old one) against the rules
    for the state of the first crossing into the event cell after the C-wave.  E: the event ends as usual (same event
    cell, one left increment `linc`, item 0 keeps its widths with Q = 3 - a and P = 3 - b, as if the unit went on in
    item 0 alone); checked where the P of item 0 and the Q of item 1 are not empty.  D (a >= 2) with the event cell
    moved 2 cells left, and A (a = 1) with it moved 2 cells right: item 0 is rewritten as an item of the C-wave,
    its `11` moved 2 cells, Q = 2 (a >= 2) or 0 (a = 1), P = 2 if b >= 2 and 0 if b = 1.  Returns a label."""
    its = r[2] + [r[3]]
    st = phases(its)
    if st is None or first not in ('A', 'D', 'E'):
        return '%s other' % first
    a, b = st[0]
    q0 = its[0][0]
    n0 = (rv[2] + [rv[3]])[0]
    q1, p1 = n0[0], n0[1]
    v = lambda w: sum(d << i for i, d in enumerate(w))
    if first == 'E':
        if not its[0][1]:
            return 'E, P of item 0 empty'
        if len(its) > 1 and not its[1][0]:
            return 'E, Q of item 1 empty'
        li = linc(r[0])
        lu = [u for u in rv[0] if u not in ('top', 'rest')]
        why = [w for w, ok in (('cell', shift == 0), ('left', li is not None and li[:len(lu)] == lu),
                               ('Q', len(q1) == len(q0) and v(q1) == (3 - a) % (1 << len(q1))),
                               ('P', p1 is not None and v(p1) == (3 - b) % (1 << len(p1)))) if not ok]
        return 'E ' + ('match' if not why else 'differ (%s)' % '+'.join(why))
    want = -2 if first == 'D' else 2      # the C-wave moves the `11` of item 0 two cells left (a >= 2) or right (a = 1)
    if first == 'D' and shift == -6:
        return rule_d6(r, rv, a, b, v)
    if first == 'A' and shift == -9:
        return rule_a9(r, rv, v)
    if shift != want:
        return '%s, cell moved otherwise' % first
    ok = (v(q1) == (0 if a == 1 else 2) % (1 << len(q1)) and p1 is not None
          and v(p1) == (2 if b >= 2 else 0) % (1 << len(p1)))
    return '%s, cell moved %d, ' % (first, shift) + ('match' if ok else 'differ')


def rule_d6(r, rv, a, b, v):
    """D with the event cell moved 6 cells left: item 0 absorbs the two left digits d0, d1 nearest the event cell.
    The new left units are linc^k of the rest (k = 2 when a = 2 and d0, d1 = 0, 2, else 1); item 0 has
    Q = 4 + 2 d0 - d1 (5 when k = 2) and P = 2 if b >= 2 else 0, modulo their widths.  With a = 2 and d0, d1 = 0, 1
    both words of the new item 0 are empty (open: empty words)."""
    us = r[0]
    if len(us) < 3 or us[0] not in (0, 1, 2) or us[1] not in (0, 1, 2):
        return 'D, cell moved -6, other'
    d0, d1 = us[0], us[1]
    n0 = (rv[2] + [rv[3]])[0]
    q1, p1 = n0[0], n0[1]
    if a == 2 and (d0, d1) == (0, 1):
        return 'D, cell moved -6, item 0 empty' if not q1 and not p1 else 'D, cell moved -6, differ'
    k = 2 if a == 2 and (d0, d1) == (0, 2) else 1
    li = us[2:]
    for _ in range(k):
        li = None if li is None else linc(li)
    lu = [u for u in rv[0] if u not in ('top', 'rest')]
    why = [w for w, ok in (('left', li is not None and li[:len(lu)] == lu),
                           ('Q', v(q1) == (5 if k == 2 else 4 + 2 * d0 - d1) % (1 << len(q1))),
                           ('P', p1 is not None and v(p1) == (2 if b >= 2 else 0) % (1 << len(p1)))) if not ok]
    return 'D, cell moved -6, ' + ('match' if not why else 'differ (%s)' % '+'.join(why))


A9 = {(1, 0): (2, 3, 1), (1, 1): (1, 3, 1), (1, 2): (0, 3, 1), (0, 0): (0, 3, 1)}


def rule_a9(r, rv, v):
    """A with the event cell moved 9 cells left: item 0 absorbs the three left digits d0, d1, d2 nearest the event
    cell (seen with d0 >= 1 and d1 <= 1).  The new left units are linc^k of the rest; item 0 has Q (2 digits) and P
    as in the table A9 by d1, d2: Q = 2 d1 - d2 and P = 3 with k = 1, and for d1 = 0 < d2: d0 = 1, d2 = 2 gives
    Q = 1, P = 3, k = 2; d0 = 2 gives Q = 4 - d2, P = 0, k = 1; d0 = 1, d2 = 1 leaves both words of item 0 empty."""
    us = r[0]
    if len(us) < 4 or any(u not in (0, 1, 2) for u in us[:3]):
        return 'A, cell moved -9, other'
    d0, d1, d2 = us[:3]
    n0 = (rv[2] + [rv[3]])[0]
    q1, p1 = n0[0], n0[1]
    if (d1, d2) in A9:
        q, p, k = A9[(d1, d2)]
    elif (d0, d1, d2) == (1, 0, 1):
        return 'A, cell moved -9, item 0 empty' if not q1 and not p1 else 'A, cell moved -9, differ'
    elif (d0, d1, d2) == (1, 0, 2):
        q, p, k = 1, 3, 2
    elif d0 == 2 and d1 == 0:
        q, p, k = 4 - d2, 0, 1
    else:
        return 'A, cell moved -9, other'
    li = us[3:]
    for _ in range(k):
        li = None if li is None else linc(li)
    lu = [u for u in rv[0] if u not in ('top', 'rest')]
    why = [w for w, ok in (('left', li is not None and li[:len(lu)] == lu),
                           ('Q', len(q1) == 2 and v(q1) == q),
                           ('P', p1 is not None and v(p1) == p % (1 << len(p1)))) if not ok]
    return 'A, cell moved -9, ' + ('match' if not why else 'differ (%s)' % '+'.join(why))


BASES = []


def transient(stages):
    """Follows STAGES stages and, at every change of stage with Z empty (any widths), runs the change cell by cell on
    a copy up to the first event at the new event cell and records what the head does after the C-wave has left
    item 1 for the last time: how far left of the event cell it goes, the states
    in which it crosses into the event cell from the right, every visit in state F (the halting state) and the cell
    it reads there, and the reading at the new event cell (Z, and where its first item starts)."""
    tr = ptab(M)
    s, cell, events, e0 = reach_stage(tr)
    print('%s: about 10^%d events from blank tape (defects.py)' % (M, len(str(events)) - 1))
    S = 'ABCDEF'
    e, stage = None, 0
    n, far, zne, first, f_one, f_all = 0, 0, 0, 0, 0, 0
    sigs, tally = {}, {}
    while stage < stages:
        ep = e
        e = find_event_cell(s, e)
        if e is None:
            print('no event cell found')
            break
        if e != ep:
            stage += 1
        while True:
            ev, r = next_event(s, e)
            if ev != 'event':
                print(ev)
                return
            if law(r) is None:
                if evNext(r[1], r[2], r[3]) is None and not r[1] and read_j(s, e) is None:
                    c = copy_sim(s)
                    v = find_event_cell(copy_sim(c), e)
                    s1 = separators(e, r)[1][0] if len(r[2]) else None
                    t, steps, left, after, sig, prev = c.t, 0, 0, False, [], c.p
                    while steps < 200000:
                        if c.st == S.index('F'):
                            f_all += 1
                            f_one += t[c.p]
                        y = c.tr[(c.st, t[c.p])]
                        t[c.p] = y[0]
                        c.p += y[1]
                        c.st = y[2]
                        steps += 1
                        if s1 is not None and c.p >= s1:
                            left, sig, after = 0, [], False
                        elif s1 is not None and prev >= s1:
                            after = True
                        if after:
                            left = min(left, c.p - e)
                            if prev > e >= c.p:
                                sig.append(S[c.st])
                        prev = c.p
                        if c.st == A and t[c.p] == 0 and c.p == v and read(c, v) is not None:
                            break
                    if s1 is None or v is None:
                        continue
                    n += 1
                    far = min(far, left)
                    rv = read(c, v)
                    zne += bool(rv[1])
                    first += tuple(t[v + 1:v + 3]) == (1, 1)
                    k = ''.join(sig)
                    sigs[k] = sigs.get(k, 0) + 1
                    cls = rules(r, rv, v - e, sig[0] if sig else None)
                    BASES.append(r)
                    tally[cls] = tally.get(cls, 0) + 1
                    if 'differ' in cls and '-v' in sys.argv:
                        its0 = r[2] + [r[3]]
                        print('  %s: phases %s, items before %s, first items after %s' % (
                            cls, phases(its0)[:2], its0[:2], (rv[2] + [rv[3]])[:2]))
                break
            j = longest(lambda x: jump(r, x))
            if j > 1:
                write(s, e, jump(r, j - 1))
        sys.stdout.flush()
    print('%d stages; %d changes of stage with Z empty and at least two items' % (stage, n))
    print('after the C-wave has left item 1 for the last time: farthest left of the event cell %d cells' % far)
    print('at the new event cell: Z not empty %d; first item starting right of it (11): %d of %d' % (zne, first, n))
    print('visits in state F during the changes: %d, on a 1: %d' % (f_all, f_one))
    print('states crossing into the event cell from the right, after the C-wave: %s' %
          ', '.join('%s %d' % kv for kv in sorted(sigs.items(), key=lambda kv: -kv[1])))
    print('the first item and the left words, by the state of the first crossing: %s' %
          ', '.join('%s %d' % kv for kv in sorted(tally.items())))


def build(ev, size=1 << 18):
    """A fresh tape that reads ev at its event cell (left units down to 'top', blank right of the last item), with
    the head there in state A; None if the units end in 'rest'."""
    us, z, its, l = ev
    s = Sim(ptab(M), size)
    t, e = s.t, size // 2
    q, lo = e - 1, None
    for u in us:
        if u == 'rest':
            return None
        if u == 'top':
            t[q - 1] = 1
            lo = q - 1
            break
        if u == 'sep':
            t[q - 3:q + 1] = bytes([1, 0, 1, 0])
            q -= 4
        else:
            t[q], t[q - 1], t[q - 2] = 0, LW[u][0], LW[u][1]
            q -= 3
    j = e + 1
    for d in z:
        t[j:j + 4] = bytes(ZW[d])
        j += 4
    for k, (qw, pw) in enumerate(its + [l]):
        t[j:j + 2] = bytes([1, 1])
        j += 2
        for d in qw:
            t[j:j + 4] = bytes(QW[d])
            j += 4
        if pw is None:
            break
        t[j:j + 2] = bytes([0, 1])
        j += 2
        for d in pw:
            t[j:j + 4] = bytes(PW[d])
            j += 4
        if k < len(its):
            t[j:j + 2] = bytes([1, 0])
            j += 2
    s.p, s.st, s.lo, s.hi, s.v = e, A, lo, j, None
    return None if lo is None or read(s, e) != ev else (s, e)


def change(ev):
    """Runs the change of stage from the reading ev on a fresh tape (`build`) up to the first event at the new event
    cell: (shift of the event cell, new reading, state of the first crossing into the event cell from the right
    after the C-wave, visits in state F on a 1), or a word for what went wrong."""
    b = build(ev)
    if b is None:
        return 'unbuilt'
    c, e = b
    v = find_event_cell(copy_sim(c), e)
    if v is None:
        return 'no event cell'
    s1 = separators(e, ev)[1][0]
    t, prev, after, sig, fone = c.t, c.p, False, [], 0
    for _ in range(200000):
        fone += c.st == 5 and t[c.p]
        y = c.tr.get((c.st, t[c.p]))
        if y is None:
            return 'HALT'
        t[c.p] = y[0]
        c.p += y[1]
        c.st = y[2]
        if c.p >= s1:
            sig, after = [], False
        elif prev >= s1:
            after = True
        if after and prev > e >= c.p:
            sig.append('ABCDEF'[c.st])
        prev = c.p
        if c.st == A and t[c.p] == 0 and c.p == v and read(c, v) is not None:
            return v - e, read(c, v), sig[0] if sig else None, fone
    return 'long'


def _job(ev):
    x = change(ev)
    return (x, None) if not isinstance(x, tuple) else (x, rules(ev, x[1], x[0], x[2]))


def sweep(stages):
    """`transient STAGES`, then every one of those changes again on a fresh tape (`build`) with each of the 27
    choices of the three left digits nearest the event cell, against `rules`; with the shift of the event cell by
    the state of the first crossing and the nearest left digits."""
    from multiprocessing import Pool
    transient(stages)
    seen, jobs = set(), []
    for r in BASES:
        if repr(r) in seen or len(r[0]) < 4 or any(u not in (0, 1, 2) for u in r[0][:3]):
            continue
        seen.add(repr(r))
        for d in range(27):
            jobs.append(([d % 3, d // 3 % 3, d // 9] + r[0][3:], r[1], r[2], r[3]))
    with Pool(4) as p:
        out = p.map(_job, jobs, chunksize=4)
    tally, shifts, fone = {}, {}, 0
    for ev, (x, cls) in zip(jobs, out):
        k = cls or x
        tally[k] = tally.get(k, 0) + 1
        if cls:
            fone += x[3]
            its = ev[2] + [ev[3]]
            narrow = len(its[0][0]) <= 3
            key = (x[2], 'Q of item 0 at most 3 digits' if narrow else 'wider', ev[0][0], ev[0][1])
            shifts.setdefault(key, set()).add(x[0])
    print('sweep: %d bases, %d changes on a fresh tape; F on a 1: %d' % (len(seen), len(jobs), fone))
    for k in sorted(tally, key=str):
        print('  %5d %s' % (tally[k], k))
    print('shift of the event cell by first crossing, width of the Q of item 0, d0, d1:')
    for k in sorted(shifts, key=str):
        print('  %s: %s' % (k, sorted(shifts[k])))


def units_from(t, q, lo):
    """The left units read leftwards from the 0 cell q, as `read` reads them: (units, cell where the reading stops,
    whether it reached the top)."""
    us = []
    while True:
        if t[q] != 0:
            return us, q, False
        if q - 1 == lo and t[q - 1] == 1:
            return us + ['top'], q, True
        if q - 3 < lo:
            return us, q, False
        x = (t[q - 1], t[q - 2])
        if x == (1, 0) and t[q - 3] == 1:
            us.append('sep')
            q -= 4
        elif x in LD:
            us.append(LD[x])
            q -= 3
        else:
            return us, q, False


LD = {(0, 1): 0, (1, 1): 1, (1, 0): 2}


def left_junction(s, v):
    """The left of the event cell v as (units, junction, old units): units that read down to the top (junction
    None), or units, then one cell x (the junction, 0 or 1), then units that read down to the top; junction '?' if
    neither.  A digit 2 followed by a junction 1 is read as a separator."""
    t = s.t
    lo = t.find(1)
    us, q, ok = units_from(t, v - 1, lo)
    if ok:
        return us, None, None
    tail, _, ok = units_from(t, q - 1, lo)
    return canon(us, t[q], tail) if ok else (us, '?', None)


def canon(us, x, tail):
    """A digit 2 and a junction 1 after it are the cells of a separator."""
    if x == 1 and us and us[-1] == 2:
        return us[:-1] + ['sep'] + tail, None, None
    return us, x, tail


def carry_in(us, c):
    """c increments into the units us (a separator doubles them): (the units it changes, the increments left)."""
    out = []
    for u in us:
        if u == 'sep':
            out.append(u)
            c *= 2
        else:
            out.append((u + c) % 3)
            c = (u + c) // 3
        if c == 0:
            break
    return out, c


def junction_carry(pj, j):
    """What a carry that runs through the units before the junction does, from the left reading pj (`left_junction`)
    at an event to the reading j at the next."""
    nu, c = carry_in(pj[0], 1)
    if c == 0:      # `read` drops the unit next to the junction, but the carry stops in it
        good = j == canon(nu + pj[0][len(nu):], pj[1], pj[2])
        return 'carry up to a junction: ' + ('stops before it' if good else 'differs')
    d = pj[2][0]    # a junction followed by a digit d <= 1 takes d + 1 increments to become a separator
    if d in (0, 1) and c >= d + 1:
        tl = pj[2][1:]
        for _ in range(2 * (c - d - 1)):
            tl = None if tl is None else linc(tl)
        good = j[1] is None and tl is not None and j[0] == nu + ['sep'] + tl
        return 'carry into junction %s: becomes a separator%s' % (pj[1], '' if good else ', differs')
    moved = j[1] in (0, 1) and len(j[2]) < len(pj[2]) and j[2] == pj[2][len(pj[2]) - len(j[2]):]
    return 'carry into junction %s before %s: %s' % (pj[1], 'a separator' if d == 'sep' else 'a digit %s' % d,
                                                      'healed' if j[1] is None else 'moves left' if moved else 'other')


def junctions(stages):
    """Follows STAGES stages from about 10^128 events (with the jumps of the law, as `check`, but looking for the
    new event cell on a copy) and checks every carry into a junction of the left words (`junction_carry`)."""
    tr = ptab(M)
    s, cell, events, e0 = reach_stage(tr)
    print('%s: about 10^%d events from blank tape (defects.py)' % (M, len(str(events)) - 1))
    s.v = getattr(s, 'v', None)
    e, stage, tally, seen = None, 0, {}, 0
    while stage < stages:
        ep = e
        e = find_event_cell(copy_sim(s), e)     # on a copy, so that no event at the new cell is skipped
        if e is None:
            print('no event cell found')
            break
        if e != ep:
            stage += 1
        while True:
            ev, r = next_event(s, e)
            if ev != 'event':
                print(ev)
                return
            while law(r) is None and linc(r[0]) is None and evNext(r[1], r[2], r[3]) is not None:
                pj = left_junction(s, e)
                ev, r = next_event(s, e)
                if ev != 'event':
                    print(ev)
                    return
                k = junction_carry(pj, left_junction(s, e)) if pj[1] in (0, 1) else 'no junction %s' % pj[1]
                tally[k] = tally.get(k, 0) + 1
            if left_junction(s, e)[1] is not None:
                seen += 1
            if law(r) is None:
                break
            j = longest(lambda x: jump(r, x))
            if j > 1:
                write(s, e, jump(r, j - 1))
        sys.stdout.flush()
    print('%d stages; %d events read with a junction in the left words; carries into a junction:' % (stage, seen))
    for k in sorted(tally):
        print('  %5d %s' % (tally[k], k))


def _settle_job(ev):
    """N_SETTLE events at the new event cell after the change from ev (on a fresh tape)."""
    s, e = build(ev)
    v = find_event_cell(copy_sim(s), e)
    if v is None:
        return ['no event cell']
    seen, prev, pj = [], None, None
    for _ in range(N_SETTLE):
        k, r = next_event(s, v, 10 ** 7)
        if k != 'event':
            seen.append(k)
            break
        j = left_junction(s, v)
        if j[1] is not None:
            seen.append('junction %s' % j[1])
        if prev is not None and law(prev) != r:
            if evNext(prev[1], prev[2], prev[3]) is None:
                seen.append('off the law: carry out of R')
            elif pj[1] is None or linc(prev[0]) is not None:
                seen.append('off the law: other')
            else:
                seen.append(junction_carry(pj, j))
        prev, pj = r, j
    return seen


N_SETTLE = 200


def settle(stages):
    """`sweep`'s changes again, each followed by N_SETTLE events at the new event cell: which events are off the
    stage law and why, the junction in the left words, and the law of a carry into a junction 0."""
    from multiprocessing import Pool
    transient(stages)
    seen, jobs = set(), []
    for r in BASES:
        if repr(r) in seen or len(r[0]) < 4 or any(u not in (0, 1, 2) for u in r[0][:3]):
            continue
        seen.add(repr(r))
        for d in range(27):
            jobs.append(([d % 3, d // 3 % 3, d // 9] + r[0][3:], r[1], r[2], r[3]))
    with Pool(4) as p:
        out = p.map(_settle_job, jobs, chunksize=8)
    events, changes = {}, {}
    for o in out:
        for k in o:
            events[k] = events.get(k, 0) + 1
        for k in set(o):
            changes[k] = changes.get(k, 0) + 1
    print('settle: %d changes on a fresh tape, %d events at the new event cell after each' % (len(jobs), N_SETTLE))
    for k in sorted(events):
        print('  %s: %d events in %d changes' % (k, events[k], changes[k]))


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    {'check': check, 'transient': transient, 'sweep': sweep, 'settle': settle, 'junctions': junctions}[sys.argv[1]](int(sys.argv[2]))
