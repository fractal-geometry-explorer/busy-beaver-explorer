"""One trip (P-step) of a clock-and-word machine, run plainly (no acceleration), with the head confined right of
the region's first cell, exactly as `Clock.P` of clock.py and `PStep` of Clock.lean: from `plc Z> prc W` to a
return `Y> j0 W'`, a wrong return (Y on the region's first cell reading h without j0), an exit (left of the
region), or a halt."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "py"))
import clockx  # noqa: E402,F401  (registers the derived machines)
import clock   # noqa: E402


class Trip:
    def __init__(self, m):
        self.C = C = clock.Clock(m)
        self.T = C.T
        self.j0 = C.jcells(C.B0)

    def run(self, W, cap=10 ** 7):
        """('ret', W') / ('wrong', None) / ('exit', state) / ('halt', None) / ('cap', None)."""
        C, T = self.C, self.T
        G = 8
        tp = bytearray(G) + C.plc + C.prc + bytearray(W) + bytearray(len(W) + 4096)
        pos, st = G + len(C.plc), C.Z
        for _ in range(cap):
            tr = T[(st, tp[pos])]
            if tr is None:
                return 'halt', None
            w, d, s = tr
            tp[pos] = w
            pos += d
            st = s
            if pos < G:
                return 'exit', st
            if pos == G and st == C.Y and tp[G] == C.h:
                if tp[G:G + len(self.j0)] == self.j0:
                    return 'ret', bytes(tp[G + len(self.j0):]).rstrip(b'\0')
                return 'wrong', None
            if pos >= len(tp) - 2:
                tp += bytearray(len(tp))
        return 'cap', None


def in_L1(W):
    """The T14 word language: runs of 1s of length 1 or 2 mod 4 separated by single 0s, the last run 2 mod 4."""
    s = ''.join(map(str, W)).rstrip('0')
    if not s or s[0] != '1' or '00' in s:
        return False
    o = [len(x) for x in s.split('0')]
    return all(x % 4 in (1, 2) for x in o[:-1]) and o[-1] % 4 == 2
