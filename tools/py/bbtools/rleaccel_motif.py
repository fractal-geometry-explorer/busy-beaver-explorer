"""Motif compression for rleaccel_rec: repeated words of mixed width, such as (10 110)^n, as single tape symbols.

With a fixed block size K the run-length tape compresses a repeated word only when its width is a multiple of K and
it sits on the block grid.  Here a tape symbol may also be a *word*: any cell string of width at most `maxw`.  A word
is a block like any other: the head enters it from one end, the base machine runs on its cells until the head leaves
(`MotifMacro.trans`, the same contract as `rleaccel.Macro.trans`), and a run w^n that the head crosses without
changing state is crossed in one chain step.  So the run-length simulator, its cycle rules and the recursive rules of
rleaccel_rec work unchanged on a tape that mixes K-blocks and words.

Words are made by *folding*, a rewrite of the cells near the head that never changes the tape contents:

  * absorb: if the entries between a run [w, c] and the head spell exactly the cells of w, they become one more
    copy: [w, c + 1] (c may be symbolic in a rule proof; the entries absorbed have concrete counts);
  * new fold: if the symbols nearest the head (entry counts expanded) are some word u repeated r >= `reps` times,
    they become [u, r].

Folding runs after every macro step, both in the concrete run (`MotifSim.basic`) and in the symbolic replay that
proves a cycle rule (the `fold_tapes` hook of `RecSim.try_prove`), and it reads only the top `W - 1` entries of each
stack, so it sees the same entries in the proof window as in the concrete run.  Where the two could still differ,
the proof simply fails to close.

Why this is sound where Iterated-Quick-Sim's motif RLE was not (holdouts/recent-proofs/followup/iterated-quick-sim.md):
nothing about a word is *inferred*.  A word's transition is computed by running the base machine on its cells, a
fold only re-chunks cells that are concretely there, and every rule is still a symbolic replay of macro steps.  So
the same argument as for K-blocks applies: the tape is always a concatenation of blocks, the head always sits at a
block boundary, and each macro step is an exact run of the base machine.

Trust level: trusted computation (Python).  tools/tests/test_rleaccel_motif.py compares tape, state, head position
and step count with direct runs, including the two machines on which Iterated-Quick-Sim's motif RLE gave false halts.

usage: python3 tools/py/bbtools/rleaccel_motif.py MACHINE [K] [SECONDS] [MAXW]
"""
import sys
import os

try:
    from .rleaccel import Macro, INF, Lin
    from .rleaccel_rec import RecSim
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel import Macro, INF, Lin  # noqa: E402
    from rleaccel_rec import RecSim  # noqa: E402


class MotifMacro(Macro):
    """Macro machine whose symbols are K-blocks (ids 0 .. 2^K - 1, as in Macro) or words (ids 2^K, 2^K + 1, ...;
    `cells` gives a word's cells, left to right)."""

    def __init__(self, m, k):
        super().__init__(m, k)
        self.nbase = 1 << k
        self.wcells = []      # id - nbase -> tuple of cells
        self.wid = {}         # tuple of cells -> id
        self._cells = {}

    def cells(self, sym):
        c = self._cells.get(sym)
        if c is None:
            if sym < self.nbase:
                c = tuple((sym >> (self.k - 1 - i)) & 1 for i in range(self.k))
            else:
                c = self.wcells[sym - self.nbase]
            self._cells[sym] = c
        return c

    def intern(self, cells):
        cells = tuple(cells)
        if len(cells) == self.k:
            v = 0
            for c in cells:
                v = v * 2 + c
            return v
        i = self.wid.get(cells)
        if i is None:
            i = self.nbase + len(self.wcells)
            self.wcells.append(cells)
            self.wid[cells] = i
        return i

    def trans(self, q, sym, d):
        key = (q, sym, d)
        r = self.memo.get(key)
        if r is not None:
            return r
        cells = list(self.cells(sym))
        w = len(cells)
        pos = 0 if d == 1 else w - 1
        steps = 0
        seen = set()
        while True:
            st = (q, pos, tuple(cells))
            if st in seen:
                r = ("loop",)
                break
            seen.add(st)
            t = self.T[(q, cells[pos])]
            if t is None:
                r = ("halt", steps + 1, tuple(cells), q, pos)
                break
            cells[pos] = t[0]
            pos += t[1]
            q = t[2]
            steps += 1
            if pos < 0 or pos >= w:
                r = ("ok", self.intern(cells), q, 1 if pos >= w else -1, steps)
                break
        self.memo[key] = r
        return r


def _root(cells):
    """the shortest u with cells = u^j"""
    n = len(cells)
    for d in range(1, n):
        if n % d == 0 and cells == cells[:d] * (n // d):
            return cells[:d]
    return cells


def _add(c, n):
    return c + n if isinstance(c, int) else c.add(n)


class MotifSim(RecSim):
    """RecSim on a MotifMacro tape, folding repeated words after every macro step (see the module docstring).
    Only the plain macro machine is supported (no back symbol)."""

    def __init__(self, m, k=1, maxw=12, reps=3, primitive=True, split=True, **kw):
        if kw.get("back"):
            raise ValueError("motif compression runs on the plain macro machine only")
        if kw.get("record"):
            raise ValueError("rleaccel_lean replays do not include folds; no Lean export for motif runs")
        super().__init__(m, k, **kw)
        self.mm = MotifMacro(m, k)
        self.maxw = maxw
        self.reps = reps
        self.primitive = primitive
        self.split = split
        self.depth = self.W - 1
        self.nfolds = 0
        self.nabsorbs = 0

    # the stacks hold entries nearest the head last; L reads left to right in index order, R in reverse
    def _absorb(self, S, right):
        """[w, c] followed (toward the head) by entries spelling w -> [w, c + 1]"""
        mm = self.mm
        if not mm.wcells:
            return False
        nb = mm.nbase
        n = len(S)
        lo = max(0, n - 1 - self.depth)
        for j in range(n - 2, lo - 1, -1):
            w, c = S[j]
            if c == INF:
                return False
            if w < nb:
                continue
            tgt = mm.cells(w)
            if right:
                tgt = tgt[::-1]
            got = 0
            ok = False
            i = j + 1
            take = 0
            while i < n:
                s, cc = S[i]
                if not isinstance(cc, int) or cc == INF:
                    break
                sc = mm.cells(s)
                if right:
                    sc = sc[::-1]
                take = 0
                while take < cc and got + len(sc) <= len(tgt) and tgt[got:got + len(sc)] == sc:
                    got += len(sc)
                    take += 1
                    if got == len(tgt):
                        break
                if got == len(tgt):
                    ok = True
                    break
                if take < cc:
                    break
                i += 1
            if ok:
                # entries j+1 .. i-1 wholly, `take` copies of entry i
                sym, rest = S[i][0], S[i][1] - take
                tail = S[i + 1:]
                del S[j + 1:]
                S[j][1] = _add(c, 1)
                if rest:
                    S.append([sym, rest])
                S.extend(tail)
                self.nabsorbs += 1
                return True
            # only the nearest word run is tried; deeper ones are behind it
            return False
        return False

    def _newfold(self, S, right):
        """the symbols nearest the head are u^r, r >= reps -> [u, r]"""
        mm = self.mm
        n = len(S)
        # u has two different symbols, so u^reps takes at least 2 reps - 1 entries with small concrete counts
        need = 2 * self.reps - 1
        if n <= need or need > self.depth:
            return False
        mw = self.maxw
        for i in range(n - need, n):
            c = S[i][1]
            if c.__class__ is not int or c == INF or (c > mw and i > n - need):
                return False
        lo = max(0, n - self.depth)
        seq = []
        width = 0
        budget = self.maxw * (self.reps + 1)
        i = n - 1
        while i >= lo and width < budget:
            s, c = S[i]
            if not isinstance(c, int) or c == INF:
                break
            ws = len(mm.cells(s))
            for _ in range(c):
                seq.append(s)
                width += ws
                if width >= budget:
                    break
            i -= 1
        reps = self.reps
        L = len(seq)
        for p in range(2, L // reps + 1):
            u = seq[:p]
            if all(x == u[0] for x in u):
                continue
            if sum(len(mm.cells(x)) for x in u) > self.maxw:
                break
            if any(seq[t] != u[t % p] for t in range(p, reps * p)):
                continue
            r = reps
            while (r + 1) * p <= L and seq[r * p:(r + 1) * p] == u:
                r += 1
            # word cells, left to right: on L the period read away from the head is right to left
            parts = [mm.cells(x) for x in (u[::-1] if not right else u)]
            cw = tuple(b for part in parts for b in part)
            word = mm.intern(_root(cw) if self.primitive else cw)
            mult = len(cw) // len(mm.cells(word))
            # remove r*p symbols from the top
            k = r * p
            while k:
                s, c = S[-1]
                if c <= k:
                    S.pop()
                    k -= c
                else:
                    S[-1][1] = c - k
                    k = 0
            if S and S[-1][0] == word and S[-1][1] != INF:
                S[-1][1] = _add(S[-1][1], r * mult)
            else:
                S.append([word, r * mult])
            self.nfolds += 1
            return True
        return False

    def _normalize_top(self, S, right):
        """a word on top that is u^j becomes [u, c*j]; with `split`, a single word on top whose width is a multiple
        of K goes back to K-blocks"""
        mm = self.mm
        s, c = S[-1]
        if s < mm.nbase or c == INF:
            return
        cw = mm.cells(s)
        u = _root(cw)
        if len(u) < len(cw):
            j = len(cw) // len(u)
            S.pop()
            self._push(S, mm.intern(u), c * j if isinstance(c, int) else Lin(0).add(c, j))
        elif self.split and c == 1 and len(cw) % mm.k == 0:
            S.pop()
            k = mm.k
            blocks = [mm.intern(cw[i:i + k]) for i in range(0, len(cw), k)]
            for b in (blocks[::-1] if right else blocks):
                self._push(S, b, 1)

    @staticmethod
    def _push(S, s, c):
        if S and S[-1][0] == s:
            if S[-1][1] != INF:
                S[-1][1] = _add(S[-1][1], c) if isinstance(c, int) else c.add(S[-1][1]) if isinstance(S[-1][1], int) \
                    else S[-1][1].add(c)
        else:
            S.append([s, c])

    def fold_tapes(self, L, R):
        for S, right in ((L, False), (R, True)):
            if len(S) > 1:
                self._normalize_top(S, right)
            for _ in range(8):
                if not (self._absorb(S, right) or self._newfold(S, right)):
                    break

    def basic(self):
        super().basic()
        if self.halted is None and self.nonhalt is None:
            self.fold_tapes(self.L, self.R)

    def tape_cells(self):
        """(cells, head index): the head is between cells[h-1] and cells[h], moving in direction self.d"""
        mm = self.mm
        left = []
        for s, c in self.L[1:]:
            left.extend(mm.cells(s) * c)
        right = []
        for s, c in reversed(self.R[1:]):
            right.extend(mm.cells(s) * c)
        return left + right, len(left)

    def width(self):
        cs, _ = self.tape_cells()
        return len(cs)

    def words(self):
        """the words on the tape now, as strings"""
        mm = self.mm
        out = set()
        for S in (self.L, self.R):
            for s, c in S:
                if s >= mm.nbase:
                    out.add("".join(map(str, mm.cells(s))))
        return sorted(out)


if __name__ == "__main__":
    import time
    import math
    sys.set_int_max_str_digits(0)
    m = sys.argv[1]
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    budget = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    maxw = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    s = MotifSim(m, k, maxw=maxw)
    t0 = time.time()
    while s.halted is None and s.nonhalt is None and time.time() - t0 < budget:
        s.run(s.nmacro + 20000)
    print("K", k, "maxw", maxw, "macro", s.nmacro, "log10steps %.2f" % math.log10(max(s.steps, 1)), "rules", s.nrules,
          "levels", s.levels, "jumps", s.njumps, "folds", s.nfolds, "absorbs", s.nabsorbs,
          "words", len(s.mm.wcells), "%.0fs" % (time.time() - t0),
          "HALT" if s.halted else (s.nonhalt or "open"))
