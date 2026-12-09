"""Token-level (macro) simulator of 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF.

Tape model (exact):  0^inf  L[0] 0 L[1] 0 ... 0 L[-1] 0 1^cb  <head>  R
  L : closed solid blocks (lengths >= 1) separated by single 0s, top = L[-1]
  cb: ones of the active block immediately left of the head
  R : zero-run lengths between consecutive 1s, read left to right; R[-1] is the run nearest the head
      (stored reversed); the run at the far right is INF.
Phases of the head (see NOTES):  LS(n)  left sweep, C at q, n ones ending at q, q+1 = 1, R from q+2
  Fs  F at the first cell of a run z ; Ds  D at the first cell of a run z ; Es(r)  E on a 0 with r zeros up to the next 1
"""
INF = 10**18

class Halt(Exception):
    pass

class Macro:
    def __init__(self):
        self.L = []          # closed blocks
        self.R = [INF]       # reversed zero-run list
        self.t = 2           # A0, B0 done: LS with n=1
        self.n = 1           # pending LS
        self.events = 0
        self.hist = {}       # event-type counts
    def cnt(self, k):
        self.hist[k] = self.hist.get(k, 0) + 1
    def run_ls(self):
        """Do one left sweep from LS(n) and the following right scan; return when the next LS is pending."""
        L, R = self.L, self.R
        n = self.n
        self.events += 1
        if n % 2 == 1:
            self.t += 2 * n + 2
            if n == 1:
                self.cnt('LS1')
                cb = 2; return self.ds(cb)
            self.cnt('LSodd')
            L.append(2); cb = n - 2
            return self.fs(cb)
        else:
            self.cnt('LSeven')
            a = L.pop() if L else 0
            b = L.pop() if L else 0
            self.t += n + a + 4
            for _ in range(n // 2 - 1):
                R.append(1)
            # Es(a+3) with cb = b+1  -> r>=3 : E,A fill, B -> LS(n = b+3), z0 = a
            self.t += 3
            R.append(a)
            self.n = b + 3
            return
    def fs(self, cb):
        L, R = self.L, self.R
        while True:
            z = R.pop()
            if z == 1:
                self.t += 2; cb += 2; continue
            if z == 2:
                self.t += 3; cb += 3; return self.ds(cb)
            if z == 3:
                self.t += 3; raise Halt('Fs3')
            if z >= 4:
                self.t += 4; R.append(z - 4 if z < INF else INF); self.n = cb + 3; self.cnt('Fs>=4'); return
            # z == 0 : F reads 1 -> erase back
            self.cnt('FE')
            self.t += cb + 2
            b = L.pop() if L else 0
            znext = R.pop()
            r = cb + 1 + znext if znext < INF else INF
            return self.es(r, b + 1)
    def ds(self, cb):
        L, R = self.L, self.R
        z = R.pop()
        if z == 0:
            self.t += 1; self.n = cb; self.cnt('D1'); return     # LS at q = s-1, the 1 at s stays, R unchanged
        L.append(cb)
        if z == 1:
            self.t += 2; return self.fs(1)
        self.t += 1
        return self.es(z - 1 if z < INF else INF, 0)
    def es(self, r, cb):
        R = self.R
        if r == 1:
            self.t += 2; return self.ds(cb + 2)
        if r == 2:
            self.t += 2; raise Halt('Es2')
        self.t += 3; R.append(r - 3 if r < INF else INF); self.n = cb + 2; self.cnt('Es>=3'); return
    def tape(self):
        """cells (string) from the leftmost 1 to the last 1, head at LS position q marked; returns (string, head index)."""
        s = ''
        for i, blk in enumerate(self.L):
            s += '1' * blk + '0'
        s += '1' * self.n
        h = len(s) - 1
        s += '1'
        for z in reversed(self.R[1:]):
            s += '0' * z + '1'
        k = len(s) - len(s.lstrip('0'))
        return s.strip('0'), h - k

if __name__ == '__main__':
    import sys
    m = Macro()
    N = int(sys.argv[1])
    try:
        while m.t < N:
            m.run_ls()
    except Halt as e:
        print('HALT', e, m.t)
    print(m.t, m.events, m.hist, len(m.L), len(m.R))
