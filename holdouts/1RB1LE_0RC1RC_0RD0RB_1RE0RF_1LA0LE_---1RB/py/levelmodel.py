"""The level model: an exact accelerator of the refill, from the epoch A = 1783 on.

The run is cut into epochs. Epoch A starts with a countdown of A at the top; it ends with a top gap of 2A + 2
zeros, and that gap is filled level by level. Each level may hold one *pending* leaf (o, a, b, s): it starts o
zeros into the next gap of its level, owes a rounds, has right run b, and s is the size of its unit (a leaf of
size f has s = f).

Filling a gap of g zeros at level L:

  - if L holds a pending leaf, it starts o zeros in; otherwise a *fresh* unit starts 6 zeros in with a leaf of
    size 1, and every pending leaf deeper than L is dropped (it belongs to an old unit and is never visited again);
  - a leaf of size f with right run b that has 6f + 6 zeros ahead makes its f rounds (6 zeros each) and dies.
    Its death gap of 2s + 2 zeros is filled at level L + 1. The next leaf of level L comes 10 zeros later and has
    size 3f + b + 2 - d, where d is 0, or the rounds owed by the leaf at level L + 1 if that fill ended by
    eating its block (below);
  - a leaf that cannot finish is cut. It makes k rounds and z = 6 + ((zeros ahead) mod 6) zeros are left
    (6, 8 or 10). It stays at level L as the pending leaf (z - 4, f - k - (z - 4), b + 3k + z, s);
  - if z = 6 the cut leaf *eats the block*: it finishes on the ones of its parent's block (2 ones a round) and
    dies at once, so its own death gap is filled at level L + 1, and level L is left empty.

An epoch: fill the top gap of 2A + 2 at level 1. If it ends with z = 6, the top leaf eats (the deficit d is its
rounds owed) and dies; then A' = 3A + 2 - d. Otherwise A' = 3A + 2.

Blocks: a leaf (a, b) that makes its rounds ends with right run B = b + 3a; a leaf eaten in its death gap pays
its owed rounds from a block of 2B + 3 ones (for an eaten leaf's own death gap B = b + owed - 4, and for the top
leaf B = 3A). The share owed / B says how much of the block an eat uses (a block used up is where a halt could come from).

python3 levelmodel.py         prints the epochs the model predicts from A = 1783, with deficits and margins
python3 levelcheck.py         checks every gap jump of the run against the model (A = 1783 ... 88009253)
"""
import sys
sys.setrecursionlimit(100000)


class Model:
    def __init__(self, memo=False, log=False):
        self.pend = {}            # level -> (o, a, b, s)
        self.memo = {} if memo else None
        self.log = [] if log else None
        self.calls = 0
        self.worst = None         # (owed / B, owed, B, level): the eat that uses the largest share of its block
        self.eats = 0

    def _log(self, x):
        if self.log is not None: self.log.append(x)

    def fill(self, g, lvl):
        p = self.pend.get(lvl)
        if not (p and p[1] > 0) and self.memo is not None:
            r = self.memo.get(g)
            if r is not None:                       # a fresh fill depends on g only
                z, owed, st = r
                for l in [l for l in self.pend if l >= lvl]: del self.pend[l]
                for dl, v in st.items(): self.pend[lvl + dl] = v
                return z, owed
            z, owed = self._fill(g, lvl)
            self.memo[g] = (z, owed, {l - lvl: v for l, v in self.pend.items() if l >= lvl})
            return z, owed
        return self._fill(g, lvl)

    def _fill(self, g, lvl):
        self.calls += 1
        p = self.pend.pop(lvl, None)
        if p and p[1] > 0:
            o, a, b, s = p
            self._log((lvl, 'P', a, b, g - o))
            if o + 6 * a + 6 > g: return self.cut(g, o, a, b, s, lvl)
            pos = o + 6 * a
            d = self.death(s, lvl, b + 3 * a)
            f, b = 3 * a + b + 2 - d, 0; pos += 10
        else:
            for l in [l for l in self.pend if l > lvl]: del self.pend[l]
            pos = 6; f, b = 1, 0
        while True:
            if f <= 0: raise RuntimeError('leaf of size %d at level %d' % (f, lvl))
            self._log((lvl, 'L', f, b, g - pos))
            if pos + 6 * f + 6 > g: return self.cut(g, pos, f, b, f, lvl)
            pos += 6 * f
            d = self.death(f, lvl, b + 3 * f)
            f, b = 3 * f + b + 2 - d, 0; pos += 10

    def cut(self, g, pos, f, b, s, lvl):
        z = 6 + ((g - pos) % 6); k = (g - pos - z) // 6
        if k > 0: self._log((lvl, 'C', f - k, b + 3 * k, z))
        self.pend[lvl] = (z - 4, f - k - (z - 4), b + 3 * k + z, s)
        return z, f - k

    def eat(self, lvl, owed, B):
        """the pending leaf of level lvl eats a block with B rounds and dies"""
        p = self.pend.pop(lvl, None)
        self._log((lvl, 'E', owed))
        if owed >= 3:
            self.eats += 1
            w = (owed / B, owed, B, lvl)
            if self.worst is None or w > self.worst: self.worst = w
            if owed > B: raise RuntimeError('a block runs out: %d rounds owed, %d in the block (level %d)' % (owed, B, lvl))
        if p: self.death(p[3], lvl, p[2] + owed - 4)

    def death(self, s, lvl, B):
        """a leaf of unit size s at level lvl, ending with right run B, dies; returns the deficit d"""
        if 2 * s - 4 <= 0: return 0
        z1, owed = self.fill(2 * s + 2, lvl + 1)
        if z1 != 6: return 0
        self.eat(lvl + 1, owed, B)
        return owed

    def epoch(self, A):
        """fill the top gap of epoch A; returns (A', d)"""
        z, owed = self.fill(2 * A + 2, 1)
        if z != 6: return 3 * A + 2, 0
        self.eat(1, owed, 3 * A)
        return 3 * A + 2 - owed, owed


def run(n, A=1783, memo=True, out=print):
    """n epochs from A = 1783 (whose levels are all empty)"""
    m = Model(memo=memo); res = []
    for i in range(n):
        A2, d = m.epoch(A)
        res.append((A, d))
        if out: out(i, A, d, m)
        A = A2
    return res, m


def main():
    import time
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    t = time.time()
    def out(i, A, d, m):
        if d or i % 10 == 0:
            print('epoch %3d  A = %.6e  deficit %s  levels %d  largest share of a block eaten so far %s  (%.0f s)'
                  % (i, A, ('%.6e (d/A = %.4f)' % (d, d / A)) if d else 0, len(m.pend), None if m.worst is None else '%.4f' % m.worst[0],
                     time.time() - t), flush=True)
    res, m = run(n, out=out)
    print('%d epochs from A = 1783, no leaf of size <= 0; deficits in %d of them; %d eats, largest share of a block eaten %s'
          % (n, sum(1 for A, d in res if d), m.eats, m.worst))


if __name__ == '__main__':
    main()
