"""How far each plain run of the phase map reaches: into the stack (left of the failing P-step's region) and into
the word, along the orbit of cwmodel.py.  Prints per stack step: K, R, the stack cells read, the word cells read."""
import sys
import cwmodel


class Probe(cwmodel.Model):
    def xrun(self, l, r, q):
        self.last = (list(l), list(r), q)
        return super().xrun(l, r, q)


def reach(M, l, r, q, cap=10 ** 8):
    """Plain run as Model.xrun; returns (outcome kind, min offset, max offset) relative to the start head."""
    T, Y, g = M.T, M.Y, M.g
    pad = 4096
    tp = bytearray(pad) + bytearray(reversed(l)) + bytearray(r) + bytearray(pad)
    p0 = pos = pad + len(l)
    ones_left = sum(l)
    st = q
    lo = hi = pos
    steps = 0
    while steps < cap:
        tr = T[(st, tp[pos])]
        if tr is None:
            return "halt", lo - p0, hi - p0, steps
        wr, d, s = tr
        tp[pos] = wr
        if d == 1:
            ones_left += wr
            pos += 1
        else:
            pos -= 1
            ones_left -= tp[pos]
        lo = min(lo, pos)
        hi = max(hi, pos)
        st = s
        steps += 1
        if st == Y and (ones_left == 0 or not any(tp[pos - g:pos])):
            if M.parse(tp, pos) is not None:
                return "ts", lo - p0, hi - p0, steps
    return "cap", lo - p0, hi - p0, steps


if __name__ == "__main__":
    m, N = sys.argv[1], int(sys.argv[2])
    M = Probe(m)
    o = M.start()
    for i in range(N):
        if o[0] != "ts":
            break
        _, l, j, w, _ = o
        kind, info, o = M.next(l, j, w)
        L, R_, q = M.last
        res = reach(M, L, R_, q)
        nst = len(M.PL) + len(M.stk(info["K"], info["R"])) if kind == "stack" else len(M.PL)
        print(i, kind[0], info.get("K", "-"), "lo", res[1], "hi", res[2], "of", len(L), "left /", len(R_), "right",
              "stack cells", nst if kind == "stack" else "-", "steps", res[3], flush=True)
