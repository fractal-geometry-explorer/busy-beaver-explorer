# Symbolic token machine (no concrete tape) for 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE.
# Config (typ, L, c, g, R) as in parity-law/tokens/macro.py; L far->near (list, top = L[-1]); R near->far.
# Missing left blocks count as length 0 (the blank end).
class Halt(Exception): pass
class Odd(Exception): pass

def push_chain(R, k, g):
    """push chain of k ones followed by g-1 zeros (g = head gap incl. head cell, None = blank)."""
    if g is None:
        assert not R
        return [(k, None)]
    z = g - 1
    if z == 1:                       # single 0 between: same chain
        k2, z2 = R[0]
        return [(k + k2, z2)] + R[1:]
    return [(k, z)] + R

def pop2(L):
    L = list(L)
    b2 = L.pop() if L else 0
    b3 = L.pop() if L else 0
    return L, b2, b3

def step(cfg):
    typ, L, c, g, R = cfg
    if typ == 'D':
        if c % 2 == 1:
            return ('S', L, 1, 0, push_chain(R, (c + 1) // 2, g)), 'Dodd'
        L2, b2, b3 = pop2(L)
        return ('D', L2, b3 + 3, b2 + 1, push_chain(R, c // 2, g)), 'Deven'
    # S at R[0]
    (k, z), rest = R[0], R[1:]
    if z is None:
        return ('D', L + [c + 1], 2 * k, None, []), 'Send'
    if z == 2:
        return ('S', L + [c + 1], 2 * k - 1, 0, rest), 'S2'
    if z == 3 or z == 1:
        raise Halt(cfg)
    if z >= 4:
        return ('D', L + [c + 1], 2 * k, z - 3, rest), 'Sgap'
    # defect z == 0
    k2, z2 = rest[0]
    rest2 = rest[1:]
    if k == 1:
        L2, b2, b3 = pop2(L)
        return ('D', L2, b3 + 3, b2 + 1, [(k2 + (c - 1) // 2, z2)] + rest2), 'Sdef1'
    if k2 >= 2:
        return ('D', L, c + 4, 2 * k - 3, [(k2 - 1, z2)] + rest2), 'Sdef'
    # k2 == 1: lone 1 after the defect, gaps merge
    if z2 is None:
        return ('D', L, c + 4, None, []), 'SdefL'
    if z2 == 0:
        raise Odd(('111', cfg))
    return ('D', L, c + 4, 2 * k - 2 + z2, rest2), 'SdefL'
