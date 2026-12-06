"""Run-length accelerated simulator for the 1RB0RA_0RC0L siblings (port of the 1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF accel).

Tape: left stack L, right stack R of [symbol, count] runs (top = nearest the head), head symbol h, state s.
Moves (all from hybrid.py / lean/Recursion.lean):
  * shift: a transition that keeps the state and direction crosses the whole run of the read symbol;
  * G(r, k) (r >= 0; G(0, k) = M_k): 0 0 (011)^r B>0 1^(2k+1) 0 1^c  ->  B>0 1^(2(r+k+1)+1) 0 1^(c+r)  when c >= k,
    the head 3r+2 cells further left, in hybrid.TG(r, k) (hybrid.TM(k) for r = 0) steps;
  * chain: t ticks M_k, ..., M_(k+t-1) at once when the left holds 2t zeros and c >= k+t-1.
Everything else is single steps.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hybrid

M48098 = "1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA"
INF = float("inf")
RMAX = 40


def push(st, sym, n):
    if n <= 0:
        return
    if st and st[-1][0] == sym:
        st[-1][1] += n
    else:
        st.append([sym, n])


def pop1(st):
    if not st:
        return 0
    s = st[-1][0]
    st[-1][1] -= 1
    if st[-1][1] == 0:
        st.pop()
    return s


def take(st, i):
    if i < len(st):
        return st[-1 - i][0], st[-1 - i][1]
    return 0, INF


def popn(st, n):
    while n > 0:
        if not st:
            return
        t = min(n, st[-1][1])
        st[-1][1] -= t
        n -= t
        if st[-1][1] == 0:
            st.pop()


def TMsum(k, t):
    """TM(k) + ... + TM(k+t-1) with TM(n) = 3*2^(n+2) - 6."""
    return 12 * (2 ** (k + t) - 2 ** k) - 6 * t


class Sim:
    def __init__(self, machine=M48098, chain=True, start=0):
        self.T = hybrid.table(machine)
        self.L, self.R, self.h, self.s, self.t = [], [], 0, start, 0
        self.halted = False
        self.chain = chain
        self.stats = {"G": 0, "M": 0, "shift": 0, "step": 0}

    def macro(self):
        if self.s != 1 or self.h != 0:
            return False
        R, L = self.R, self.L
        s0, a = take(R, 0)
        if s0 != 1 or a % 2 == 0 or a < 3:
            return False
        if take(R, 1) != (0, 1):
            return False
        s2, c = take(R, 2)
        if s2 != 1:
            return False
        k = a // 2
        if c < k:
            return False
        # left: (1^2 0^1)^(r-1) 1^2 0^(>=3)  or  0^(>=2)
        r, i = 0, 0
        while True:
            sy, n = take(L, i)
            if sy == 1 and n == 2:
                sz, nz = take(L, i + 1)
                if sz != 0:
                    return False
                if nz == 1:
                    r += 1; i += 2
                    if r > RMAX:
                        return False    # not applied (only a speed limit): single steps instead
                    continue
                if nz >= 3:
                    r += 1; break
                return False
            if sy == 0 and r == 0 and n >= 2:
                break
            return False
        if r == 0:
            z = take(L, 0)[1]
            t = 1
            if self.chain:
                t = min(z // 2 if z != INF else INF, c - k + 1)
                t = max(1, t)
            del R[-3:]
            if z != INF:
                popn(L, 2 * t)
            push(R, 1, c); push(R, 0, 1); push(R, 1, 2 * (k + t) + 1)
            self.t += TMsum(k, t)
            self.stats["M"] += t
        else:
            del R[-3:]
            popn(L, 3 * r - 1)          # r frames 1^2, r-1 single 0s between them
            if take(L, 0)[1] != INF:
                popn(L, 3)                  # the last frame's 0 and the two 0s
            push(R, 1, c + r); push(R, 0, 1); push(R, 1, 2 * (r + k + 1) + 1)
            self.t += hybrid.TG(r, k)
            self.stats["G"] += 1
        self.h = 0
        return True

    def step(self):
        tr = self.T[(self.s, self.h)]
        if tr is None:
            self.halted = True
            return
        w, d, ns = tr
        near, far = (self.R, self.L) if d == 1 else (self.L, self.R)
        if ns == self.s:
            sym, cnt = take(near, 0)
            if sym == self.h and cnt != INF:
                near.pop()
                push(far, w, cnt + 1)
                self.h = pop1(near)
                self.t += cnt + 1
                self.stats["shift"] += 1
                return
        push(far, w, 1)
        self.h = pop1(near)
        self.s = ns
        self.t += 1
        self.stats["step"] += 1

    def at_left_end(self):
        return self.s == 1 and self.h == 0 and all(sy == 0 for sy, _ in self.L)

    def blocks(self):
        """the right side as a list of 1-block lengths if separated by single 0s (else None)."""
        out = []
        for i in range(len(self.R) - 1, -1, -1):
            sy, n = self.R[i]
            if sy == 1:
                out.append(n)
            elif n != 1 and i != 0:
                return None
        return out

    def rle(self):
        parts = ["ABCDEF"[self.s] + ">" + str(self.h)]
        for sy, n in reversed(self.R):
            parts.append(str(sy) if n == 1 else f"{sy}^{n}")
        while parts and parts[-1].startswith("0"):
            parts.pop()
        return " ".join(parts)


def events(limit, machine=M48098, chain=True):
    s = Sim(machine, chain)
    while s.t < limit and not s.halted:
        if s.at_left_end():
            yield s.t, s
        if not s.macro():
            s.step()
    if s.halted:
        yield s.t, s


def phases(machine=M48098, maxphase=10**9, maxtime=None, start=0):
    """yield (phase, step, list) at the start of every counter phase (head at the left end on K(1, b), list = b and the rest)."""
    import time
    t0 = time.time(); ph = 0
    s = Sim(machine, start=start)
    while not s.halted:
        if s.at_left_end():
            b = s.blocks()
            if b and b[0] == 3:
                ph += 1
                yield ph, s.t, b[1:]
                if ph >= maxphase or (maxtime and time.time() - t0 > maxtime):
                    return
        if not s.macro():
            s.step()
    yield "HALT", s.t, s.rle()


if __name__ == "__main__":
    # usage: python3 accel.py MAXPHASE [MACHINE] [MAXSECONDS] [START STATE, default A]
    # 1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF from blank = this table (48098's) mirrored, started in state D.
    import time
    machine = sys.argv[2] if len(sys.argv) > 2 else M48098
    t0 = time.time()
    for ph, t, b in phases(machine, int(sys.argv[1]), float(sys.argv[3]) if len(sys.argv) > 3 else None,
                            "ABCDEF".index(sys.argv[4]) if len(sys.argv) > 4 else 0):
        d = int(t.bit_length() * 0.30103) + 1
        print(ph, d, len(b), b if len(b) <= 12 else (b[:6], "...", b[-3:]), f"[{time.time()-t0:.1f}s]", flush=True)
