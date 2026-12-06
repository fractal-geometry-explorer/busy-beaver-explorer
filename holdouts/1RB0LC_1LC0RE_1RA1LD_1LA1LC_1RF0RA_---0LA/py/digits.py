"""The zone's higher digits (trusted computation, observations).

usage: gcc -O3 -o /tmp/cyclemap c/cyclemap.c && /tmp/cyclemap iter 1000000 1000 | python3 py/digits.py

Reads the output of `cyclemap iter` (one line per cycle: index, cells added on the left, length of U, depth of the
carry, last 120 cells of U; and the whole U every 1,000th cycle) and prints:

  1. the shape of U: its first two cells, its length mod 3, the three-cell words it is made of and the pairs of
     neighbouring words that occur (from the whole U every 1,000th cycle);
  2. the carry's depth (how far left of U's right end it reaches) and the chance of a left burst against the length
     of U, with the mean change of length per cycle: the restoring drift that keeps the zone a few hundred cells wide;
  3. the second digit: the last 21 cells of U take six values, which follow a cycle of three or four cycles; the
     transitions, and how often the 3-cell word 46 to 48 cells from U's right end predicts the branch;
  4. the third level: the lengths of the runs of three-cycle branches between two four-cycle branches, and the number
     of distinct factors of that sequence (it does not look periodic or Sturmian).
"""
import collections
import sys

S21 = "001101100100110010010"       # the branch point of the second digit (see below)
A21 = "101100100100110010011"       # its successor on the three-cycle branch


def main():
    lens, bursts, depths, sufs, fulls = [], [], [], [], []
    for line in sys.stdin:
        f = line.split()
        if not f:
            continue
        if f[0] == "START":
            u = f[3]
            fulls.append(u)
            lens.append(len(u)); sufs.append(u[-120:]); bursts.append(None); depths.append(None)
        elif f[0] == "U":
            fulls.append(f[2])
        elif f[0].isdigit():
            bursts[-1] = int(f[1]); depths[-1] = int(f[3])           # the cycle from the previous U
            lens.append(int(f[2])); sufs.append(f[4]); bursts.append(None); depths.append(None)
        else:
            print("stopped:", line.strip()); break
    n = len(lens) - 1
    print(f"{n} cycles")

    # 1. shape of U
    words, pairs = collections.Counter(), collections.Counter()
    for u in fulls:
        assert u[:2] == "11" and len(u) % 3 == 2, u[:10]
        w = [u[i:i + 3] for i in range(2, len(u), 3)]
        words.update(w); pairs.update(zip(w, w[1:]))
    print("\n1. U = 11 followed by three-cell words;", len(fulls), "samples; '000' in a sample:",
          sum("000" in u for u in fulls))
    print("   words:", dict(words.most_common()))
    print("   word pairs that occur:", len(pairs), "of", len(words) ** 2)
    print("   pairs that never occur:", sorted(a + "." + b for a in words for b in words if (a, b) not in pairs))

    # 2. carry depth and bursts
    print("\n2. carry depth (cells left of U's right end): fraction of cycles reaching at least d")
    dd = [d for d in depths[:n]]
    print("  ", ", ".join(f"{d}: {sum(x >= d for x in dd) / n:.4f}" for d in (44, 50, 100, 150, 200, 250, 300, 350, 400)))
    bs = collections.Counter(bursts[:n])
    print("   cells added on the left per cycle:", dict(sorted(bs.items())))
    print("   length of U | cycles | chance of a burst | mean change of length per cycle")
    b = collections.defaultdict(lambda: [0, 0, 0])
    for L, x in zip(lens[:n], bursts[:n]):
        k = L // 25 * 25; b[k][0] += 1; b[k][1] += x > 0; b[k][2] += x
    for k in sorted(b):
        m, nb, cells = b[k]
        if m >= 20:
            print(f"   {k:3d}-{k + 24:3d} | {m:7d} | {nb / m:.4f} | {cells / m - 3:+.2f}")
    print(f"   length of U: min {min(lens)}, max {max(lens)}, mean {sum(lens) / len(lens):.1f}")

    # 3. second digit
    t = collections.Counter((a[-21:], c[-21:]) for a, c in zip(sufs, sufs[1:]))
    vals = sorted({a for a, _ in t} | {c for _, c in t})
    print(f"\n3. the last 21 cells of U at cycle starts: {len(vals)} values")
    for v in vals:
        print(f"   {v} ->", {c: m for (a, c), m in t.items() if a == v})
    br = [(a, "a" if c[-21:] == A21 else "b") for a, c in zip(sufs, sufs[1:]) if a[-21:] == S21]
    tab = collections.Counter((a[-48:-45], x) for a, x in br)
    print("   at", S21, "the next cycle takes the three-cycle branch (a) or the four-cycle branch (b);")
    print("   word 46-48 cells from U's right end against the branch:", dict(sorted(tab.items())))
    good = tab[("110", "a")] + tab[("011", "b")]
    print(f"   '110' -> a and '011' -> b in {good} of {len(br)} branchings ({good / len(br):.4f})")
    for m in (21, 48, 75, 84, 120):
        d = collections.defaultdict(set)
        for a, x in br:
            d[a[-m:]].add(x)
        print(f"   last {m} cells determine the branch: {sum(len(v) == 1 for v in d.values())} of {len(d)} suffixes")

    # 4. third level
    w = "".join(x for _, x in br)
    runs = [len(r) for r in w.split("b")[1:-1]]
    print("\n4. runs of a between two b:", dict(sorted(collections.Counter(runs).items())))
    s = "".join(map(str, runs))
    print("   distinct factors of the run sequence by length:",
          ", ".join(f"{k}: {len({s[i:i + k] for i in range(len(s) - k)})}" for k in range(1, 13)))


if __name__ == "__main__":
    main()
