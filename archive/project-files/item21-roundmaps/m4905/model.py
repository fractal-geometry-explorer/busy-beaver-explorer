"""Phase map of 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA on structured states (model for the Lean map).

States (tuples):
  ('A', bl)              left-end tape  E> 0 1 a^x0 110 a^x1 ... 110 a^xk      (bl a tuple of ints)
  ('S', segs, rest)      sweep, D-mode:  segs  M D>  a^y0 110 a^y1 ...        (rest = (y0, y1, ...))
  ('B', segs, rest)      sweep after an empty block:  segs M 011 B>  a^y0 110 ...
  ('F', segs, T, rest)   sweep stopped:  segs a^T0 1 a^T1 ... 1 a^Tj 0 F>  a^y0 110 ...
  ('R', segs, Rb)        drains:  segs a^r0 1 a^r1 ... 1 a^rk D>  (blank right)
  ('T', segs, Lb, Rr)    return:  segs a^l0 1 ... 1 a^lj  E> 1 1 a^s0 110 a^s1 ...  (Rr = (s0, ...))
segs: tuple of (patch, g): the patch word then b^g; patch 0 = none (first group, blank left of it).
a = 01, b = 0111, M = 0110101.
"""
A_, B_ = '01', '0111'
M = '0110101'
PW = {0: '', 1: A_ * 2 + '1' + A_ * 3, 2: A_ * 3 + '1' + A_ * 4 + '1' + A_ * 3, 3: A_ * 3 + '1' + A_ * 3 + '1' + A_ * 3}


def eseg(segs):
    return ''.join(PW[p] + B_ * g for p, g in segs)


def eblocks(bs, sep='1'):
    return sep.join(A_ * x for x in bs)


def erest(rest):
    return '110'.join(A_ * x for x in rest)


def enc(s):
    """(left bits, state, right bits), tape order, blank beyond"""
    t = s[0]
    if t == 'A':
        return '', 'E', '01' + A_ * s[1][0] + ''.join('110' + A_ * x for x in s[1][1:])
    if t == 'S':
        return eseg(s[1]) + M, 'D', erest(s[2])
    if t == 'B':
        return eseg(s[1]) + M + '011', 'B', erest(s[2])
    if t == 'F':
        return eseg(s[1]) + eblocks(s[2]) + '0', 'F', erest(s[3])
    if t == 'R':
        return eseg(s[1]) + eblocks(s[2]), 'D', ''
    if t == 'T':
        return eseg(s[1]) + eblocks(s[2]), 'E', '11' + erest(s[3])
    raise ValueError(s)


class Stuck(Exception):
    pass


def setlast(segs, g):
    return segs[:-1] + ((segs[-1][0], g),)


def step(s):
    """-> (next state or None for halt, label)"""
    t = s[0]
    if t == 'A':
        bl = s[1]
        x0, rest = bl[0], bl[1:]
        if x0 == 1 and rest:
            return None, 'H1'
        if rest:
            if x0 % 2 == 1 and x0 >= 3:
                return ('S', ((0, (x0 - 5) // 2 + 2),), rest), 'A1o'
            if x0 % 2 == 0 and x0 >= 2:
                return ('F', ((0, (x0 - 4) // 2 + 1),), (4,), rest), 'A1e'
            raise Stuck('A small %r' % (bl,))
        if x0 % 2 == 1 and x0 >= 5:
            return ('R', ((0, (x0 - 5) // 2 + 3),), (1,)), 'A0o'
        if x0 % 2 == 0 and x0 >= 4:
            return ('R', ((0, (x0 - 4) // 2 + 1),), (2, 1, 1)), 'A0e'
        raise Stuck('A small single %r' % (bl,))
    if t == 'S':
        segs, rest = s[1], s[2]
        x, more = rest[0], rest[1:]
        p, g = segs[-1]
        if g >= 1:
            if more:
                if x % 2 == 0 and x >= 4:
                    return ('S', setlast(segs, g - 1) + ((1, (x - 6) // 2 + 2),), more), 'Pe'
                if x == 2:
                    return ('S', setlast(segs, g - 1) + ((1, 0),), more), 'P2'
                if x == 0:
                    return ('B', segs, more), 'P0'
                if x % 2 == 1 and x >= 5:
                    return ('F', setlast(segs, g - 1) + ((1, (x - 7) // 2 + 2),), (4,), more), 'Po'
                if x == 3:
                    return ('F', setlast(segs, g - 1), (2, 7), more), 'P3'
                raise Stuck('S small %r' % (s,))
            if x % 2 == 0 and x >= 4:
                return ('R', setlast(segs, g - 1) + ((1, (x - 6) // 2 + 3),), (1,)), 'Le'
            if x % 2 == 1 and x >= 7:
                return ('R', setlast(segs, g - 1) + ((1, (x - 7) // 2 + 2),), (2, 1, 1)), 'Lo'
            raise Stuck('S last small %r' % (s,))
        # g == 0: borrow from the group before the patch
        if len(segs) >= 2 and segs[-1][0] == 1 and segs[-2][1] >= 1 and more:
            if x % 2 == 0 and x >= 6:
                return ('S', setlast(segs[:-1], segs[-2][1] - 1) + ((2, (x - 6) // 2 + 2),), more), 'Ne'
            if x % 2 == 1 and x >= 7:
                return ('F', setlast(segs[:-1], segs[-2][1] - 1) + ((2, (x - 7) // 2 + 2),), (4,), more), 'No'
        raise Stuck('S borrow %r' % (s,))
    if t == 'B':
        segs, rest = s[1], s[2]
        x, more = rest[0], rest[1:]
        p, g = segs[-1]
        if g >= 2 and not more:
            if x % 2 == 0 and x >= 6:
                return ('R', setlast(segs, g - 2) + ((3, (x - 6) // 2 + 1),), (2, 1, 1)), 'BLe'
            if x % 2 == 1 and x >= 7:
                return ('R', setlast(segs, g - 2) + ((3, (x - 7) // 2 + 3),), (1,)), 'BLo'
        if g >= 2 and more:
            if x % 2 == 0 and x >= 6:
                return ('F', setlast(segs, g - 2) + ((3, (x - 6) // 2 + 1),), (4,), more), 'Be'
            if x % 2 == 1 and x >= 7:
                return ('S', setlast(segs, g - 2) + ((3, (x - 7) // 2 + 2),), more), 'Bo'
        raise Stuck('B %r' % (s,))
    if t == 'F':
        segs, T, rest = s[1], s[2], s[3]
        x, more = rest[0], rest[1:]
        if more:
            return ('F', segs, T[:-1] + (T[-1] + x + 1, 0), more), 'Fx'
        return ('R', segs, T[:-1] + (T[-1] + x + 1,)), 'FL'
    if t == 'R':
        segs, Rb = s[1], s[2]
        p, g = segs[-1]
        if p != 0 and g >= 1:
            # g trips of the drain, then the patch joins the blocks
            if len(Rb) == 1:
                R2 = (Rb[0] + 3 * g,)
            else:
                R2 = (Rb[0] + g,) + Rb[1:-1] + (Rb[-1] + 2 * g,)
            pre = {1: (2, 3), 2: (3, 4, 3), 3: (3, 3, 3)}[p]
            R3 = pre[:-1] + (pre[-1] + R2[0],) + R2[1:]
            return ('R', segs[:-1], R3), 'D%d' % p
        if p != 0 and g == 0:
            pre = {1: (2, 3), 2: (3, 4, 3), 3: (3, 3, 3)}[p]
            return ('R', segs[:-1], pre[:-1] + (pre[-1] + Rb[0],) + Rb[1:]), 'J%d' % p
        if p == 0 and g >= 2:
            k = g - 1
            if len(Rb) == 1:
                R2 = (Rb[0] + 3 * k,)
            else:
                R2 = (Rb[0] + k,) + Rb[1:-1] + (Rb[-1] + 2 * k,)
            return ('R', ((0, 1),), R2), 'D0'
        if p == 0 and g == 1:
            # the first b: 0^inf 0111 a^r0 ... -> 0^inf 01 a^r0 ... (last +2), then the return starts
            R2 = Rb[:-1] + (Rb[-1] + 2,)
            if len(R2) == 1:
                return ('A', (R2[0] + 1,)), 'D00s'
            return ('T', (), (1 + R2[0],) + R2[1:-1], (R2[-1],)), 'D00'
        if p == 0 and g == 0:
            if len(Rb) == 1:
                return ('A', (Rb[0],)), 'Rzs'
            return ('T', (), Rb[:-1], (Rb[-1],)), 'Rz'
        raise Stuck('R %r' % (s,))
    if t == 'T':
        segs, Lb, Rr = s[1], s[2], s[3]
        if len(Lb) == 2 and Lb[-1] == 1:
            p = Lb[0] - 2
            if p < 0:
                raise Stuck('T01 small %r' % (s,))
            return ('A', (p, 0, Rr[0] + 1) + Rr[1:]), 'T01'
        if len(Lb) >= 3 and Lb[-1] == 1:
            p = Lb[-2] - 2
            if p < 0:
                raise Stuck('T1 small %r' % (s,))
            return ('T', segs, Lb[:-2], (p, 0, Rr[0] + 1) + Rr[1:]), 'Tm1'
        if len(Lb) >= 2:
            p = Lb[-1] - 2
            if p < 0:
                raise Stuck('T small %r' % (s,))
            return ('T', segs, Lb[:-1], (p, Rr[0] + 1) + Rr[1:]), 'Tm'
        if len(Lb) == 1:
            p = Lb[0] - 2
            if p < 0:
                raise Stuck('T0 small %r' % (s,))
            return ('A', (p, Rr[0] + 1) + Rr[1:]), 'T0'
        raise Stuck('T %r' % (s,))
    raise ValueError(s)
