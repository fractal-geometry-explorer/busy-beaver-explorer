"""Writes StageTrans.lean for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---: the end of a change of stage after the first
crossing, for every case of the left digits next to the event cell.

At a change of stage of class D or A (`StageChange.lean`) the head comes back onto the event cell in state D or A,
with the first item rewritten by the C-wave.  From there to the next event the machine reads only the event cell,
the two lowest digits of the first item's Q and the nearest left units, except that it may send increments into
the left units further away (`linc`).  This script runs that stretch with both ends of the tape left opaque: the left
units past the nearest ones (a list `rest` of units, `lenc BL rest`) and the right side past the two Q digits (any
tape `Xr`).  A visit of `rest` in state D is an increment (`linc_sound`, one hypothesis `linc n rest = some r1`
each); any other read of an opaque end stops the script with an error.  It stops at the new event: state A on a 0
at the expected cell with `11` to its right (a first candidate whose lowest Q digit reads `0011` is not one; the run
goes on to a second increment of the left words).

For each case it writes the transient (`tr_*`, steps by `rfl` in chunks of 20, joined by `steps_seq`) and the whole
change of stage on a wide chain (`change_*`): `first_cross_*_wide` of StageChange.lean, then the transient, with the
new first item read in the grammar where its digits allow it.

Cases (d0, d1, d2 are the nearest left digits, nearest first):
  D, a = 2, 3:  d0 = 2: the event cell moves 2 cells left; d0 = 0, 1 and any d1: 6 cells left.
  A:            d0 = 1, 2 and d1 = 0, 1, any d2: 9 cells left; d0 = 1, 2 and d1 = 2: 2 cells right.
Not covered: A with d0 = 0 (the head walks over a run of 0 digits of any length), separators and the top among
the nearest units, and the narrow first items.

usage: python3 stage_trans_gen.py > .../lean/StageTrans.lean
"""
M = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'
S = 'ABCDEF'
TR = {}
for _i, _blk in enumerate(M.split('_')):
    for _r in (0, 1):
        _x = _blk[3 * _r:3 * _r + 3]
        if _x[0] != '-':
            TR[(S[_i], _r)] = (int(_x[0]), _x[1], _x[2])
LW = {0: (0, 1), 1: (1, 1), 2: (1, 0)}   # a digit's cells left of its 0 cell, leftwards
UN = {0: '.d0', 1: '.d1', 2: '.d2'}
DR = [0, 0, 0, 1, 0, 0, 0, 1]                        # the two lowest Q digits of crossD
AR = [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1]            # 10 11 and two Q digits of newItem
CH = 20


class Fail(Exception):
    pass


def left_cells(units):
    out = []
    for u in units:
        out += list(LW[u]) + [0]
    return out


def run(left, right, st, shift):
    """The segments ('steps', n) / ('linc',) from the first crossing to the new event at `shift`."""
    L, R, segs, n, pos = list(left), list(right), [], 0, 0
    for k in range(20000):
        if k and st == 'A' and R[:3] == [0, 1, 1] and R[3:7] != [0, 0, 1, 1] and pos == shift:
            if n:
                segs.append(('steps', n))
            return segs
        if not R:
            raise Fail('right end read in %s' % st)
        w, d, s2 = TR[(st, R[0])]
        if d == 'L' and not L:
            raise Fail('left end entered in %s' % st)
        R[0] = w
        if d == 'R':
            L.insert(0, R.pop(0))
            pos += 1
        else:
            R.insert(0, L.pop(0))
            pos -= 1
        st, n = s2, n + 1
        if not L and st == 'D':
            segs += [('steps', n), ('linc',)]
            n = 0
            L.insert(0, R.pop(0))
            st, pos = 'E', pos + 1
    raise Fail('no event')


def chunks(segs, left, right, st):
    """The configurations along the segments, steps cut into chunks of CH: (kind, n, before, after)."""
    L, R, k, out = list(left), list(right), 0, []
    for sg in segs:
        if sg[0] == 'steps':
            for c in [CH] * (sg[1] // CH) + ([sg[1] % CH] if sg[1] % CH else []):
                before = (list(L), list(R), st, k)
                for _ in range(c):
                    w, d, s2 = TR[(st, R[0])]
                    R[0] = w
                    if d == 'R':
                        L.insert(0, R.pop(0))
                    else:
                        R.insert(0, L.pop(0))
                    st = s2
                out.append(('steps', c, before, (list(L), list(R), st, k)))
        else:
            before = (list(L), list(R), st, k)
            L, R, st, k = [0], R[1:], 'E', k + 1
            out.append(('linc', k, before, (list(L), list(R), st, k)))
    return out, (L, R, st, k)


def cells(cs, tail):
    for c in reversed(cs):
        tail = 'cons %s (%s)' % ('true' if c else 'false', tail)
    return tail


def blist(cs):
    return '[' + ', '.join('true' if c else 'false' for c in cs) + ']'


def rests(k):
    return ['rest'] + ['r%d' % i for i in range(1, k + 1)]


def cfg(c, rs, rtail):
    L, R, st, k = c
    return '⟨%s, %s, .%s⟩' % (cells(L, 'lenc BL %s' % rs[k]), cells(R, rtail), st)


def emit(name, doc, binders, hyps, start, left, right, st, segs, ltail, rtail):
    """A theorem: from `start` (whose cells are `left`, `right`), the segments, to the final configuration.  The
    left tail after k increments is ltail(k), the right tail rtail."""
    out, fin = chunks(segs, left, right, st)

    def cf(c):
        L, R, q, k = c
        return '⟨%s, %s, .%s⟩' % (cells(L, ltail(k)), cells(R, rtail), q)
    lines = ['/-- %s -/' % doc, 'theorem %s %s%s :' % (name, binders, hyps),
             '    ∃ t, steps t %s =' % start, '      some %s := by' % cf(fin)]
    names = []
    rs = rests(fin[3])
    for i, (kind, n, b, af) in enumerate(out):
        lhs = start if i == 0 else cf(b)
        if kind == 'steps':
            lines.append('  have s%d : steps %d %s = some %s := rfl' % (i, n, lhs, cf(af)))
        else:
            lines.append('  obtain ⟨t%d, s%d⟩ := linc_sound BL n %s %s h%d %s (%s)' % (
                i, i, rs[n - 1], rs[n], n, 'true' if b[1][1] else 'false', cells(b[1][2:], rtail)))
        names.append('s%d' % i)
    chain = names[-1]
    for nm in reversed(names[:-1]):
        chain = 'steps_seq trans %s (%s)' % (nm, chain)
    lines.append('  exact ⟨_, %s⟩' % chain)
    return '\n'.join(lines), fin


def run_until(left, right, st, stop):
    """Like `run`, with a stop condition on (L, R, st, pos)."""
    L, R, segs, n, pos = list(left), list(right), [], 0, 0
    for k in range(20000):
        if k and stop(L, R, st, pos):
            if n:
                segs.append(('steps', n))
            return segs
        if not R:
            raise Fail('right end read in %s' % st)
        w, d, s2 = TR[(st, R[0])]
        if d == 'L' and not L:
            raise Fail('left end entered in %s' % st)
        R[0] = w
        if d == 'R':
            L.insert(0, R.pop(0))
            pos += 1
        else:
            R.insert(0, L.pop(0))
            pos -= 1
        st, n = s2, n + 1
        if not L and st == 'D':
            segs += [('steps', n), ('linc',)]
            n = 0
            L.insert(0, R.pop(0))
            st, pos = 'E', pos + 1
    raise Fail('no stop')


def zero_run():
    """Class A with d0 = 0: the end at the event cell (`tr_A_end`), the middle at the first nonzero digit
    (`tr_A_mid_xy`) and the whole change of stage over a run of i + 1 zeros (`change_Ap2_0_xy`)."""
    texts, chs, rows = [], [], []
    right = [1] + AR
    segs = run_until([], right, 'B', lambda L, R, st, pos: st == 'A' and R[:3] == [0, 1, 1] and pos == 2)
    endt, endf = emit('tr_A_end', 'Class A over a run of 0 digits: the last steps, back at the event cell in B.',
                      '{Lx Xr : Tape}', '', '⟨Lx, %s, .B⟩' % cells([1], 'app %s Xr' % blist(AR)),
                      [], right, 'B', segs, lambda k: 'Lx', 'Xr')
    assert endf[1][:3] == [0, 1, 1] and digits(endf[1][3:]) == [0, 0], endf
    texts.append(endt)
    for x in (1, 2):
        for y in (0, 1, 2):
            us = (x, y)
            left = [0] + left_cells(us)
            segs = run_until(left, [1, 1, 0], 'A', lambda L, R, st, pos: not R and pos == 3 and st == 'B')
            k = sum(1 for sg in segs if sg[0] == 'linc')
            rs = rests(k)
            units = '(' + ' :: '.join(UN[u] for u in us) + ' :: rest)'
            hyps = ''.join(' (h%d : linc n %s = some %s)' % (i, rs[i - 1], rs[i]) for i in range(1, k + 1))
            binders = '{BL T : Tape} %s{%s : List LU}' % ('{n : Nat} ' if k else '', ' '.join(rs))
            doc = ('Class A over a run of 0 digits: at the first nonzero digits %d, %d the head turns back, sending %d '
                   'increment%s into the left words past them, and enters the run again in B.') % (x, y, k, '' if k == 1 else 's')
            mt, mf = emit('tr_A_mid_%d%d' % us, doc, binders, hyps,
                          '⟨cons false (lenc BL %s), app [true, true, false] T, .A⟩' % units,
                          left, [1, 1, 0], 'A', segs, lambda kk: 'lenc BL %s' % rs[kk], 'T')
            texts.append(mt)
            Lc = cells(mf[0], 'lenc BL %s' % rs[k])
            Xa = 'Xa b (kindOf xs) w m (chainOut xs)'
            R0 = 'cons true (app %s (%s))' % (blist(AR), Xa)
            name = 'change_Ap2_0_%d%d' % us
            fin_l = cells(endf[0], 'rep i [true, false, false] (%s)' % Lc)
            lines = ['/-- **A change of stage**, class A, the nearest left digits a run of i + 1 zeros and then %d, %d: '
                     'the event cell moves 2 cells right, the run of zeros is read 2 cells off its alignment, and the '
                     'first item is the C-wave\'s new item. -/' % us,
                     'theorem %s (BL : Tape) (xs : List WItem) (b : Ph) (w m i : Nat) %s{%s : List LU}%s :' % (
                         name, '{n : Nat} ' if k else '', ' '.join(rs), hyps),
                     '    ∃ t, steps t ⟨cons false (lenc BL (List.replicate (i + 1) LU.d0 ++ %s)), '
                     'cons false (inItem .one b (wA b w) m (chainIn xs)), .A⟩ =' % units,
                     '      some ⟨%s, cons false (newItem .one b (kindOf xs) (wA b w) m (chainOut xs)), .A⟩ := by' % fin_l,
                     '  obtain ⟨t1, c1⟩ := first_cross_A_wide xs b (wA b w) m (lenc BL (List.replicate (i + 1) LU.d0 ++ %s))' % units,
                     '  rw [newItem_A, zeros_lenc] at c1',
                     '  rw [zeros_lenc, newItem_A\']',
                     '  have c2 := walkL (i + 1) (cons false (lenc BL %s)) (app %s (%s))' % (units, blist(AR), Xa),
                     '  rw [walk_rot] at c2',
                     '  obtain ⟨t3, c3⟩ := tr_A_mid_%d%d (BL := BL) (T := rep i [true, true, false] (%s))%s' % (
                         x, y, R0, ''.join(' h%d' % j for j in range(1, k + 1))),
                     '  have c4 := walkR i (%s) (%s)' % (Lc, R0),
                     '  obtain ⟨t5, c5⟩ := tr_A_end (Lx := rep i [true, false, false] (%s)) (Xr := %s)' % (Lc, Xa),
                     '  exact ⟨_, steps_seq trans c1 (steps_seq trans c2 (steps_seq trans c3 (steps_seq trans c4 c5)))⟩']
            chs.append('\n'.join(lines))
            rows.append('| `%s` | 0 (i + 1 times), %d, %d | 12 i + %d | %d |' % (
                name, x, y, 7 + sum(sg[1] for sg in segs if sg[0] == 'steps') + 5 * 0 + 4, k))
    return texts, chs, rows


def digits(cs):
    """The Q digits of a run of cells (0001 = 0, 0101 = 1), or None."""
    if len(cs) % 4:
        return None
    out = []
    for i in range(0, len(cs), 4):
        g = cs[i:i + 4]
        if g == [0, 0, 0, 1]:
            out.append(0)
        elif g == [0, 1, 0, 1]:
            out.append(1)
        else:
            return None
    return out


def theorem(cls, sh, a, us):
    """(tr theorem, change theorem, summary) for one case."""
    left = [0] + left_cells(us)
    if cls == 'D':
        right, st0 = [1 if a == 2 else 0] + DR, 'D'
    else:
        right, st0 = [1] + AR, 'A'
    segs = run(left, right, st0, sh)
    out, fin = chunks(segs, left, right, st0)
    k = fin[3]
    rs = rests(k)
    tag = '%s%s%s_%s' % (cls, 'm' if sh < 0 else 'p', abs(sh), ''.join(map(str, us)))
    if cls == 'D':
        tag = 'D%s%d_a%d_%s' % ('m' if sh < 0 else 'p', abs(sh), a, ''.join(map(str, us)))
    units = '(' + ' :: '.join(UN[u] for u in us) + ' :: rest)'
    start = '⟨cons false (lenc BL %s), %s, .%s⟩' % (
        units, cells([right[0]], 'app %s Xr' % blist(right[1:])), st0)
    hyps = ''.join(' (h%d : linc n %s = some %s)' % (i, rs[i - 1], rs[i]) for i in range(1, k + 1))
    binders = '{BL Xr : Tape} %s{%s : List LU}' % ('{n : Nat} ' if k else '', ' '.join(rs))
    what = 'class %s%s, nearest left digits %s: the event cell moves %d cells%s, %d increment%s of the left words past them' % (
        cls, ', a = %d' % a if cls == 'D' else '', ', '.join(map(str, us)), abs(sh), ' left' if sh < 0 else ' right', k,
        '' if k == 1 else 's')
    lines = ['/-- The transient, %s. -/' % what,
             'theorem tr_%s %s%s :' % (tag, binders, hyps),
             '    ∃ t, steps t %s =' % start,
             '      some %s := by' % cfg(fin, rs, 'Xr')]
    names = []
    for i, (kind, n, b, af) in enumerate(out):
        lhs = start if i == 0 else cfg(b, rs, 'Xr')
        if kind == 'steps':
            lines.append('  have s%d : steps %d %s = some %s := rfl' % (i, n, lhs, cfg(af, rs, 'Xr')))
        else:
            lines.append('  obtain ⟨t%d, s%d⟩ := linc_sound BL n %s %s h%d %s (%s)' % (
                i, i, rs[n - 1], rs[n], n, 'true' if b[1][1] else 'false', cells(b[1][2:], 'Xr')))
        names.append('s%d' % i)
    chain = names[-1]
    for nm in reversed(names[:-1]):
        chain = 'steps_seq trans %s (%s)' % (nm, chain)
    lines.append('  exact ⟨_, %s⟩' % chain)
    tr = '\n'.join(lines)

    # the whole change of stage on a wide chain
    fl, fr = fin[0], fin[1]
    N = 'nextT (kindOf xs) (chainOut xs)'
    hyps_c = hyps
    if cls == 'D':
        ph = {2: '.two', 3: '.three'}[a]
        X = 'Xd b w m (%s)' % N
        lhs = '⟨cons false (lenc BL %s), cons false (inItem %s b w m (chainIn xs)), .A⟩' % (units, ph)
        qs = digits(fr[3:]) if fr[:3] == [0, 1, 1] else None
        if qs is not None:
            new_r = 'cons false (item0 (%s ++ qz b w) (pD b m) (%s))' % (blist(qs), N)
            reading = 'the new first item has Q = %s (lowest first) followed by the zeros of the old Q, and the P of the C-wave' % (
                ''.join(map(str, qs)))
        else:
            new_r = cells(fr, X)
            reading = 'the new first item is not in the grammar (both words empty)'
        new = '⟨%s, %s, .A⟩' % (cells(fl, 'lenc BL %s' % rs[k]), new_r)
        clines = ['/-- **A change of stage**, %s; %s. -/' % (what, reading),
                  'theorem change_%s (BL : Tape) (xs : List WItem) (b : Ph) (w m : Nat) %s{%s : List LU}%s :' % (
                      tag, '{n : Nat} ' if k else '', ' '.join(rs), hyps),
                  '    ∃ t, steps t %s =' % lhs,
                  '      some %s := by' % new,
                  '  obtain ⟨t1, c1⟩ := first_cross_%s_wide xs b w m (lenc BL %s)' % ('D2' if a == 2 else 'D3', units),
                  '  rw [crossD_split] at c1',
                  '  obtain ⟨t2, c2⟩ := tr_%s (BL := BL) (Xr := %s)%s' % (tag, X, ''.join(' h%d' % i for i in range(1, k + 1)))]
        if qs is not None:
            clines.append('  have e : %s = %s := by rw [← item0_of]; rfl' % (cells(fr, X), new_r))
            clines.append('  rw [e] at c2')
        clines.append('  exact ⟨_, steps_seq trans c1 c2⟩')
    else:
        X = 'Xa b (kindOf xs) w m (chainOut xs)'
        lhs = '⟨cons false (lenc BL %s), cons false (inItem .one b (wA b w) m (chainIn xs)), .A⟩' % units
        c2i = fr == [0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1]
        new_r = 'cons false (newItem .one b (kindOf xs) (wA b w) m (chainOut xs))' if c2i else cells(fr, X)
        new = '⟨%s, %s, .A⟩' % (cells(fl, 'lenc BL %s' % rs[k]), new_r)
        clines = ['/-- **A change of stage**, %s%s. -/' % (what, "; the first item is the C-wave's new item" if c2i else ''),
                  'theorem change_%s (BL : Tape) (xs : List WItem) (b : Ph) (w m : Nat) %s{%s : List LU}%s :' % (
                      tag, '{n : Nat} ' if k else '', ' '.join(rs), hyps),
                  '    ∃ t, steps t %s =' % lhs,
                  '      some %s := by' % new,
                  '  obtain ⟨t1, c1⟩ := first_cross_A_wide xs b (wA b w) m (lenc BL %s)' % units,
                  '  rw [newItem_A] at c1'] + (["  rw [newItem_A']"] if c2i else []) + [
                  '  obtain ⟨t2, c2⟩ := tr_%s (BL := BL) (Xr := %s)%s' % (tag, X, ''.join(' h%d' % i for i in range(1, k + 1))),
                  '  exact ⟨_, steps_seq trans c1 c2⟩']
    return tr, '\n'.join(clines), (tag, sum(s[1] for s in segs if s[0] == 'steps'), k)


def cases():
    for a in (2, 3):
        yield 'D', -2, a, (2,)
        for d0 in (0, 1):
            for d1 in (0, 1, 2):
                yield 'D', -6, a, (d0, d1)
    for d0 in (1, 2):
        for d1 in (0, 1):
            for d2 in (0, 1, 2):
                yield 'A', -9, 1, (d0, d1, d2)
        yield 'A', 2, 1, (d0, 2)


HEAD = '''import StageChange

/-! # The end of a change of stage, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

Generated by `py/stage_trans_gen.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

After the first crossing (`StageChange.lean`) the change of stage ends in a few dozen steps that read only the event
cell, the two lowest digits of the first item's Q and the nearest left digits, and send one or two increments into
the left words further away.  Each `tr_*` theorem is that stretch for one case of the nearest left digits, for any
left units `rest` beyond them and any tape `Xr` right of the two Q digits; each `change_*` theorem is the whole change
of stage on a wide chain (every item after the first with Q of at least 2 and P of at least 3 digits, R followed by
blank tape): from the event to the next event, with the new left units and the new first item.

| case | digits | steps | increments of `rest` |
|---|---|---|---|
%s

Class D: the event cell moves 2 cells left when d0 = 2 (the left words are then read 2 cells off their old alignment,
`py/stage_change.py` *settle*), else 6 cells left, and the first item takes in d0 and d1: its new Q is
4 + 2 d0 - d1 (5 when a = 2 and d0, d1 = 0, 2, the case with two increments; both words empty when a = 2 and
d0, d1 = 0, 1), its P is the C-wave's.  Class A: the event cell moves 9 cells left when d1 <= 1 (the first item
takes in d0, d1, d2), else 2 cells right. -/

namespace H64715
open TM
set_option linter.unusedVariables false

'''

if __name__ == '__main__':
    trs, chs, rows = [], [], []
    for c in cases():
        tr, ch, row = theorem(*c)
        trs.append(tr)
        chs.append(ch)
        rows.append('| `%s` | %s | %d | %d |' % (row[0], ', '.join(map(str, c[3])), row[1], row[2]))
    zt, zc, zr = zero_run()
    trs += zt
    chs += zc
    rows += zr
    print(HEAD % '\n'.join(rows) + '/-! ## The transients -/\n\n' + '\n\n'.join(trs) +
          '\n\n/-! ## The whole change of stage on a wide chain -/\n\n' + '\n\n'.join(chs) + '\n\nend H64715')
