"""One meeting of the head with a group of clusters, with the phase in which the head leaves to the right.
Phase = index in the 4-cycle of travel A1 A0 B1 D0 minus the position, mod 4: it does not change while the head travels
right through alternating cells.  To the left the head travels in one way only.  Used by depth.py."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro2
from macro import Halt, TooFar, RPH, RSET
TH = 10; FAR = 4 * 10**5
class Sim(macro2.Sim2):
    def _adv(self, s2, key, r, d):
        self.idx = (RSET[(s2, macro2.r_exit_bit(key, r))] + d) % 4
        return RPH[self.idx][0]
MEMO = {}; CACHE = {}
def run1(kind, cl, gap, k, side, s):
    """one meeting inside a group.  kind 'M' group between links, 'E' left edge.  Coordinates: first cell of the first
    cluster is 0 before the meeting.  returns (clusters, gaps, position of the first cluster, where), where =
    'L' | ('R', phase) | (k, side, s)"""
    key = (kind, cl, gap, k, side, s); r = CACHE.get(key)
    if r is not None: return r
    S = Sim.__new__(Sim); S.TH = TH; S.memo = MEMO; S.uses = {}; S.steps = 0; o = 1 if kind == 'M' else 0
    S.cl = ([b'\1'] if o else []) + list(cl) + [b'\1']; S.gap = ([FAR] if o else []) + list(gap) + [FAR]; S.k = k + o; S.side = side; S.s = s
    end = sum(map(len, cl)) + sum(gap) + FAR                 # position of the right dummy, fixed
    try: S.meet()
    except Halt: CACHE[key] = 'H'; return 'H'
    except TooFar: CACHE[key] = 'F'; return 'F'
    c2 = tuple(S.cl[o:-1]); g2 = tuple(S.gap[o:-1]) if c2 else ()
    p0 = end - (sum(map(len, c2)) + sum(S.gap[o:])) if c2 else 0
    if o and S.k == 0: w = 'L'
    elif S.k == len(S.cl) - 1: w = ('R', (S.idx - (end - 1)) % 4)
    else: w = (S.k - o, S.side, S.s)
    r = CACHE[key] = (c2, g2, p0 % 4, w); return r
