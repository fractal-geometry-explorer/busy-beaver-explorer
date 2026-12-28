#!/usr/bin/env python3
"""Tiles and far ends of the tidy signal for the nine machines (see section 9 of README.md and lean/Tidy.lean).

  tidy.py          print the tiles of up to 9 cells and, for each machine, a far end that takes the signal
  tidy.py lean     write lean/TidyNine.lean

Letters: b, a = the state in which the head comes from the left; f = the state in which it comes back.  The tables below have the
states renamed so that b, c, a, f are E, F, C, D (mirrored where the core runs to the left).
"""
import itertools, os, sys

MACHINES = [  # name, label in Nine.lean, mirrored, states b c a f
    ("1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC", "H5380", 0, "EFCD"),
    ("1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF", "H173888", 0, "FADE"),
    ("1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF", "H129932", 0, "BCAF"),
    ("1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---", "H25733", 1, "CDBA"),
    ("1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE", "H111043", 0, "ABFE"),
    ("1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD", "H78071", 0, "EFDC"),
    ("1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF", "H51276", 0, "BCAF"),
    ("1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA", "H144929", 1, "DECB"),
    ("1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC", "H28668", 0, "ABFE")]
P = "bbbaaa"
SIG = [P[i:] + P[:i] for i in range(6)]


def table(m, mirrored):
    t = {}
    for i, r in enumerate(m.split("_")):
        for b in (0, 1):
            x = r[3 * b:3 * b + 3]
            t["ABCDEF"[i], b] = None if x[0] == "-" else (int(x[0]), 1 if (x[1] == "R") != bool(mirrored) else -1, x[2])
    return t


def feed(t, names, word, letters, blank=False):
    """the word after the letters and the letters it hands on (blank: only 0s to its right), or None"""
    b, _, a, f = names
    w, out = list(map(int, word)), ""
    for x in letters:
        p, s = 0, {"b": b, "a": a}[x]
        while p >= 0:
            if p == len(w):
                if blank:
                    w.append(0)
                else:
                    if s not in (b, a) or not w:
                        return None
                    out += "b" if s == b else "a"
                    p, s = p - 1, f
            r = t[s, w[p]]
            if r is None:
                return None
            w[p], s = r[0], r[2]
            p += r[1]
            if s not in (b, a) and p == len(w) and not blank:
                return None
        if s != f:
            return None
    return "".join(map(str, w)), out


def tile(t, names, w, i):
    r = feed(t, names, w, SIG[i])
    return SIG.index(r[1]) if r and "0101" + r[0] == w + "0101" and r[1] in SIG else None


def far_end(t, names, j):
    """(u, E): one period begun at j puts the tile u in front of E, which only blank tape follows"""
    best = None
    for e in ["", "01", "0101", "010101", "01011", "010111", "0101111", "01010"]:
        for _ in range(40):
            r = feed(t, names, e, SIG[j], True)
            if r is None:
                break
            n = "0101" + r[0].rstrip("0")
            if len(n) > len(e) and n.endswith(e) and tile(t, names, n[:len(n) - len(e)], j) == j:
                best = min(best or (99,), (len(e), n[:len(n) - len(e)], e))
                break
            e = n
    return best and best[1:]


def tiles(t, names, size):
    for n in range(1, size + 1):
        for w in map("".join, itertools.product("01", repeat=n)):
            for i in range(6):
                j = tile(t, names, w, i)
                if j is not None:
                    yield w, i, j


def lean():
    L = lambda w: "[" + ", ".join("true" if c == "1" else "false" for c in w) + "]"
    walls = [x for x in tiles(table(MACHINES[0][0], 0), MACHINES[0][3], 7) if x[0].strip("01") == "" and "11" in x[0] or "00" in x[0]]
    walls = [x for x in walls if len(x[0]) <= 7]
    out = ["import Tidy", "import Nine", "", "/-!", "# The tidy signal in eight of the nine machines", "",
           "Written by `py/tidy.py lean`.  For each machine: clean ground hands on both letters, each kind of wall is a tile in the phases",
           "listed in `walls`, and there is a far end that takes the signal for ever.  So a row of such walls, however many and at whatever",
           "distances, followed by that far end and blank tape, answers any number of periods (`…_tidy`).  All checked by Lean's kernel.", "-/", "",
           "namespace Tidy", "", "open TM Core Nine", "",
           "/-- Ground and walls (`11`, `111`, `00` on alternating ground) with the phase of the signal before and behind them. -/",
           "def walls : List (List Bool × Nat × Nat) :=", "  [" + ",\n   ".join(f"({L(w)}, {i}, {j})" for w, i, j in [("01", i, (i + 3) % 6) for i in range(6)] + walls) + "]", ""]
    for m, h, mir, names in MACHINES:
        t = table(m, mir)
        ends = [(j, far_end(t, names, j)) for j in range(6)]
        ends = [(len(e[0]) + len(e[1]), j, e) for j, e in ends if e]
        if not ends:
            continue
        _, j, (u, e) = min(ends)
        d = f"(mir {h})" if mir else h
        q = " ".join(f".{names[k]}" for k in (0, 2, 3))
        out += [f"/-- `{m}`: the far end `{e or 'blank'}` grows by `{u}` with each period begun at letter {j}. -/",
                f"theorem {h}_ok : groundOk {d} {q} = true ∧ (walls.all fun w => tile {d} {q} w.2.1 w.2.2 w.1) = true",
                f"    ∧ tile {d} {q} {j} {j} {L(u)} = true ∧ endOk {d} {q} {j} 60 {L(u)} {L(e)} = true := by",
                "  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel", "",
                f"theorem {h}_tidy {{i : Nat}} {{W : List Bool}} (hW : Row {d} {q} i {j} W) (k : Nat) :",
                f"    Seq {d} .{names[3]} (sigs .{names[0]} .{names[2]} i k) (rep k gr (app W (app {L(e)} blank)))",
                f"      (app W (rep k {L(u)} (app {L(e)} blank))) :=",
                f"  tidy {h}_ok.1 hW {h}_ok.2.2.1 {h}_ok.2.2.2 k", ""]
    out += ["end Tidy", ""]
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../lean/TidyNine.lean"), "w").write("\n".join(out))


if __name__ == "__main__":
    if sys.argv[1:] == ["lean"]:
        lean()
    else:
        for m, h, mir, names in MACHINES:
            t = table(m, mir)
            print(m, len(list(tiles(t, names, 9))), "tiles;", {j: far_end(t, names, j) for j in range(6)})
