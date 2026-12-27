"""When can the twins halt?  Works on the rules in tools/outside/counters/multiplier.py.

A visit runs dry when it empties the stack and reaches the left end of the tape.  Call a word clean if 111 occurs in it
at most at the very front, and, in twin 2a's second reading mode (state D), if it does not begin with a 1.
  small   for every stack of at most 5 tokens and every clean word of at most 7 cells, one step: no halt, and the next word
          is clean, except after a dry visit on a word that begins 011
  run     follows the run from blank tape for SECONDS and lists the dry visits on a word that is not blank
Only whole visits are counted here, not the visits inside one that runs dry (lean/Watch.lean counts those too). What the small
cases show is proved in general in tools/lean/TM/Multiplier.lean (not_halts_of_visits).
usage: python3 dryvisits.py [SECONDS]   (about 10 seconds, plus SECONDS for each twin; default 25)"""
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), *[".."] * 3, "tools", "outside", "counters"))
import multiplier as M  # noqa: E402


def text(w):
    return "".join(map(str, reversed(w))).rstrip("0")


def clean(mode, w):
    return "111" not in w[1:] and not (mode == "A" and w.startswith("1"))


def dry(mode, stack, w):
    """Does this step make a visit that empties the stack?"""
    return mode == "R" and (w[:1] in ("", "0") or w[:2] == "11") and not M.visits(list(stack), 1)[0]


def small(m):
    x, n, on011, bad = M.Multiplier(m), 0, 0, []
    words = [""] + ["".join(c) + "1" for k in range(7) for c in itertools.product("01", repeat=k)]
    for k in range(6):
        for st in itertools.product(range(4 if m == M.TWIN_D else 3), repeat=k):
            for w in words:
                for mode in "RA" if m == M.TWIN_D else "R":
                    if not clean(mode, w):
                        continue
                    n += 1
                    s = [mode, list(st), [int(c) for c in reversed(w)]]
                    if dry(mode, st, w) and w.startswith("011"):
                        on011 += 1
                    elif not x.step(s) or not clean(s[0], text(s[2])):
                        bad.append((mode, st, w))
    print(f"{m}: {n} clean states, {on011} of them with a dry visit on 011; exceptions among the others: {len(bad)}", bad[:3])
    return bad


def run(m, seconds):
    x = M.Multiplier(m)
    s, steps, blank, seen, t0 = x.start, 47, 0, [], time.time()
    while time.time() - t0 < seconds:
        w = text(s[2])
        if dry(s[0], s[1], w):
            if w:
                seen.append((steps, w[:12]))
            else:
                blank += 1
        k = x.step(s)
        steps += k
        if not k:
            print("HALT")
            break
    print(f"{m}: to 10^{len(str(steps)) - 1} steps, dry on a blank word {blank} times, on another word {len(seen)} times:", seen)


if __name__ == "__main__":
    wrong = [small(m) for m in M.MACHINES]
    for m in M.MACHINES:
        run(m, float(sys.argv[1]) if len(sys.argv) > 1 else 25)
    sys.exit(any(wrong))
