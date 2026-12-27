"""Real round words against the list of forms of c/lowforms.cpp.  README, "What stands below a fixed height".

A form keeps the tokens of a round word below height H and writes X for every maximal stretch of the path at height H or more.
A stretch disturbs what follows by the units it adds to e (x + 1 = 2^h + e) and by the part of the calls it loses, both in units
of 2^-H (the calls in units of 2^-(H + 1) and of the gains in front of the stretch).

usage: python3 lowforms.py check PROGRAM H N WORDS SEED   rounds of random words that keep to the bounds: the next form is in the list
       python3 lowforms.py run ROUNDS H [START]           form and disturbance along the run (START = A, B, C or E)
"""
import random
import subprocess
import sys
from fractions import Fraction

from roundmap import first_round, formulas


def heights(w):
    path = [0]
    for t in w:
        path.append(path[-1] + (1 if t == "V" else -1))
    return path


def form(w, H):
    """The form of w, or None if the path does not start with H + 1 Vs."""
    if not w.startswith("V" * (H + 1)):
        return None
    path, out = heights(w), "X"
    for i in range(H, len(w)):
        if min(path[i], path[i + 1]) < H:
            out += w[i]
        elif out[-1] != "X":
            out += "X"
    end = path[-1]
    while end < 0 and out[-1] == "K":
        out, end = out[:-1], end + 1
    return out + "K" * end


def disturbances(w, H):
    """(units of e, units of lost calls) for every maximal stretch of w at height H or more."""
    path = heights(w)
    xs, modes, ns, _ = formulas(w)
    gains, before = 0, []
    for i, t in enumerate(w):
        before.append(gains)
        gains += t != "V" and modes[i + 1] == "B" and ns[i] > 0
    before.append(gains)

    def lost(i):
        return 1 - Fraction((2 if modes[i] == "B" else 1) * ns[i], 2 ** (1 + path[i] + 3 * before[i]))

    found, i = [], H
    while i < len(path):
        if path[i] < H:
            i += 1
            continue
        end = i
        while end + 1 < len(path) and path[end + 1] >= H:
            end += 1
        e = xs[end] - xs[i]
        found.append((e, float((lost(end) - lost(i)) * 2 ** (H + 1 + 3 * before[i]))))
        i = end + 1
    return found


def random_word(rng, H):
    w, h = "V" * (H + rng.randint(1, 3)), 0
    h = len(w)
    up = rng.choice([0.4, 0.5, 0.6])
    for _ in range(rng.randint(4, 60)):
        t = "V" if h == 0 or rng.random() < up else rng.choice("KQ")
        w, h = w + t, h + (1 if t == "V" else -1)
    return w + "".join(rng.choice("KQ") for _ in range(h))


def check(program, H, N, words, seed):
    rng, pairs = random.Random(seed), []
    while len(pairs) < words:
        w = random_word(rng, H)
        for _ in range(8):
            try:
                new = formulas(w)[3]
            except AssertionError:
                break                                       # no next round
            if max(max(d) for d in disturbances(w, H)) <= N and w[:H + 1] == "V" * (H + 1):
                pairs.append((form(w, H), form(new, H)))
            w = new + "K" * max(0, heights(new)[-1])
            if len(w) > 400:
                break
    olds = sorted({a for a, _ in pairs})
    out = subprocess.run([program, "next", str(H), str(N), "5"], input="\n".join(olds), capture_output=True, text=True, check=True).stdout
    following = {line.split()[0]: set(line.split()[1:]) for line in out.splitlines()}
    missing = [(a, b) for a, b in pairs if b not in following[a]]
    print(f"{len(pairs)} rounds from {len(olds)} forms: {len(missing)} next forms missing in the list", *missing[:3])
    return not missing


def run(rounds, H, start):
    w = first_round(start)[1]
    for r in range(rounds + 1):
        f = form(w, H)
        if f:
            d = disturbances(w, H)
            print(f"round {r}: {len(w)} tokens, form {f}, largest disturbance: e {max(a for a, _ in d)}, calls {max(b for _, b in d):.2g}")
        w = formulas(w)[3]


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["check"] and len(a) == 6:
        sys.exit(not check(a[1], *map(int, a[2:])))
    if a[:1] == ["run"] and len(a) in (3, 4):
        run(int(a[1]), int(a[2]), a[3] if len(a) == 4 else "A")
    else:
        sys.exit(__doc__)
