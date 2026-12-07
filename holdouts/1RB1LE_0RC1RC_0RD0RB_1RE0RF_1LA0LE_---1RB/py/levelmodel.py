"""A recursive model of the refill: gaps filled level by level (a draft of the level accelerator).

Model. Every gap is filled at some level. A level may hold a *pending* leaf (o, a, b, s): o zeros come first, then
a rounds are owed, b is its right run and s the size of its unit. Filling a gap of g zeros at a level:

  - the pending leaf (if any) makes its a rounds (6 zeros each) if o + 6a + 6 <= g; otherwise it is cut;
  - otherwise a fresh unit starts with a leaf of size 1;
  - a leaf (f, b, s) that finishes dies: its death gap of 2s - 4 zeros is filled one level deeper; if that fill
    ends on a round boundary (6 zeros left) the cut leaf there eats the block and d = its rounds owed, else d = 0;
    the block is spawned as the next leaf, of size 3f + b + 2 - d, 10 zeros further on;
  - a leaf that cannot finish is cut: z = 6 + ((g - pos) mod 6) zeros are left, it makes k = (g - pos - z) / 6
    rounds, and it stays at this level as the pending leaf (z - 4, f - k - (z - 4), b + 3k + z, s).

What it reproduces (python3 levelmodel.py):
  1. the sub-run in a fresh gap: leaves 1, 5, 16, 46, 140, ... (16 -> 46 is the one deficit, from the cut at 28);
  2. the cut rule of py/subrun.py, zeros left, for 450 gap sizes;
  3. on the top gaps from A = 120725 on, started from the run's first leaf: the two-leaf shape, A' = 3A + 2 and the
     zeros left 8, 10, 8, ... in every epoch, but not the exact leaf sizes after the first epoch or two. The model
     does not yet know the pending leaves of the deeper levels at the start, or what a pending leaf does on a
     block (ones fuel, 2 ones a round) instead of a gap.
"""
import sys, random
sys.setrecursionlimit(10000)

class Model:
    def __init__(self): self.pend = {}; self.calls = 0; self.log = []
    def fill(self, g, lvl, depth=0):
        self.calls += 1
        if self.calls > 2_000_000: raise RuntimeError('too many calls')
        pos = 0; p = self.pend.pop(lvl, None)
        if p and p[1] > 0:
            o, a, b, s = p
            if o + 6 * a + 6 <= g:
                pos = o + 6 * a; self.log.append((depth, 'pending', a))
                d = self.death(s, lvl, depth)
                leaf = (3 * a + b + 2 - d, 0); pos += 10
            else:
                z = 6 + ((g - o) % 6); k = (g - o - z) // 6
                self.pend[lvl] = (z - 4, a - k - (z - 4), b + 3 * k + z, s)
                return z, a - k
        else:
            leaf = (1, 0)
        while True:
            f, b = leaf
            if f <= 0: raise RuntimeError('leaf of size %d' % f)
            if pos + 6 * f + 6 <= g:
                pos += 6 * f; self.log.append((depth, 'leaf', f))
                d = self.death(f, lvl, depth)
                leaf = (3 * f + b + 2 - d, 0); pos += 10
            else:
                z = 6 + ((g - pos) % 6); k = (g - pos - z) // 6
                self.log.append((depth, 'cut', f))
                self.pend[lvl] = (z - 4, f - k - (z - 4), b + 3 * k + z, f)
                return z, f - k
    def death(self, s, lvl, depth):
        if 2 * s - 4 <= 0: return 0
        z1, owed = self.fill(2 * s - 4, lvl + 1, depth + 1)
        return owed if z1 == 6 else 0

def main():
    m = Model(); m.fill(10**7, 1)
    print('1. leaves of a fresh gap of 10^7 zeros:', [x[2] for x in m.log if x[0] == 0])
    from subrun import predict
    gs = list(range(3000, 3300, 2)) + [random.randrange(3000, 10**9) // 2 * 2 for _ in range(300)]
    bad = 0
    for g in gs:
        m = Model(); z, _ = m.fill(g, 1)
        bad += z != predict(g)[1]
    print('2. zeros left, model against the cut rule: %d of %d gap sizes differ' % (bad, len(gs)))
    # 3. top gaps: first leaf of A = 120725 from the run (o, a1, b1, size of its unit)
    m = Model(); m.pend[1] = (6, 33477, 2275, 34238)   # 34238: the fresh leaf of A = 40241
    A = 120725; zs = []; ok = True
    for _ in range(14):
        m.log = []; m.calls = 0
        z, owed = m.fill(2 * A + 2, 1)
        top = [x for x in m.log if x[0] == 0]
        ok &= len(top) == 2 and z in (8, 10)
        zs.append(z); A = 3 * A + 2 - (owed if z == 6 else 0)
    print("3. 14 top gaps from A = 120725: two leaves and no deficit in each: %s; zeros left %s" % (ok, zs))

if __name__ == '__main__':
    main()
