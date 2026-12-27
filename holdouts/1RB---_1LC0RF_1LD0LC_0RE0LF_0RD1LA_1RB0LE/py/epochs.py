"""The present counter of 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE, from the fresh wall at step 4,492,849 to its end, computed
by arithmetic; lean/Epochs.lean (written by `lean` below) checks every line.

Seen from the edge between two digits, everything the head does is made of two signals, b and d (lean/Signals.lean).  One
sweep sends the 15 signals  bdbbb bdbbb bdbbb  into digit 0, so all sweeps together send the periodic word bdbbb bdbbb ...
A digit abcde turns this word into the same word, starting at a place that only d and e decide, and sends on exactly 15
signals for every 40 it gets.  So the state of the whole row after N signals needs only arithmetic on N, and so does the
number of the sweep in which the end of the wall is first asked something it does not answer in the usual way.  That one
sweep (a turn) is run cell by cell, and the next epoch begins.

usage: python3 epochs.py table       the two signals on the 32 digits, found by running the machine
       python3 epochs.py run         the 14 epochs of the present counter
       python3 epochs.py check       the arithmetic against the machine, sweep by sweep (walls of c/walldump.c to 10^9 steps)
       python3 epochs.py lean > ../lean/Epochs.lean
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import carry  # noqa: E402

TM = {(i, b): (int(r[3 * b]), 1 if r[3 * b + 1] == "R" else -1, r[3 * b + 2]) if r[3 * b] != "-" else None
      for i, r in zip("ABCDEF", carry.M.split("_")) for b in (0, 1)}
WORD = "bdbbb"
PS = {"00": 1, "01": 3, "10": 0, "11": 2}
PAD = 24                      # blank cells kept behind the wall
TURNS = 14
FIRST = 4492849               # steps from blank tape to the fresh wall


class Halt(Exception):
    pass


def visit(t, q):
    """The head enters the list t at its first cell in state q; returns the state in which it leaves to the left."""
    p = 0
    while p >= 0:
        r = TM[q, t[p]]
        if r is None:
            raise Halt
        t[p], q = r[0], r[2]
        p += r[1]
    return q


def signal(t, s):
    """Send signal s into the list t (changed in place); False if the answer is not a usual one."""
    if s == "b":
        return visit(t, "B") == "C"
    a = visit(t, "D")
    if a == "E":
        a = visit(t, "D") == "D" and visit(t, "E") == "A"
    else:
        a = a == "F"
    return a and all(visit(t, "B") == "C" for _ in range(4))


def cells(d):
    it = iter(d)
    return "".join(next(it) if x == "x" else x for x in carry.SKEL)


def digit_of(w):
    return "".join(w[i] for i in carry.FREE) if all(x in ("x", y) for x, y in zip(carry.SKEL, w)) else None


def table():
    """T[s][d] = (new digit, signals sent on), with every possible answer from the right."""
    out = {"b": {}, "d": {}}
    for s in "bd":
        for x in range(32):
            d = f"{x:05b}"
            got = set()
            stack = [()]                                   # the answers to the questions D sent on, F or E
            while stack:
                ans = stack.pop()
                t, sent, it, state, more = list(map(int, cells(d))), "", iter(ans), None, False

                def enter(q):
                    nonlocal sent, state, more
                    p = 0
                    while 0 <= p:
                        if p == 25:
                            sent += q
                            if q == "B":
                                q = "C"
                            elif q == "D" and state != "E":
                                state = next(it, None)
                                if state is None:
                                    more = True
                                    return None
                                q = state
                            elif q == "D":
                                q, state = "D", "D"
                            else:
                                assert q == "E" and state == "D"
                                q, state = "A", None
                            p = 24
                            continue
                        r = TM[q, t[p]]
                        t[p], q = r[0], r[2]
                        p += r[1]
                    return q
                if s == "b":
                    ok = enter("B") == "C"
                else:
                    a = enter("D")
                    ok = a == "F" or (a == "E" and enter("D") == "D" and enter("E") == "A")
                    ok = ok and all(enter("B") == "C" for _ in range(4))
                if more:
                    stack += [ans + ("F",), ans + ("E",)]
                    continue
                assert ok
                sent = sent.replace("DDE", "D")
                w = ""
                while sent:
                    if sent.startswith("DBBBB"):
                        w, sent = w + "d", sent[5:]
                    else:
                        assert sent[0] == "B"
                        w, sent = w + "b", sent[1:]
                got.add((digit_of("".join(map(str, t))), w))
            assert len(got) == 1, (s, d, got)
            out[s][d] = got.pop()
    return out


T = table()


def feed(d, w):
    out = ""
    for s in w:
        d, o = T[s][d]
        out += o
    return d, out


def digit_n(p, n, d):
    d, out = feed(d, [WORD[(p + i) % 5] for i in range(n % 40)])
    return d, 15 * (n // 40) + len(out)


def row_n(ds, n):
    """The row ds after n signals of the word: the new row, and how many signals have left it."""
    p, out = 0, []
    for d in ds:
        e, n = digit_n(p, n, d)
        out.append(e)
        p = PS[d[3:]]
    return out, n


def split(w):
    """A wall (string) as digits and end."""
    assert w.startswith(carry.H)
    ds, i = [], 44
    while len(w) >= i + 25 and digit_of(w[i:i + 25]):
        ds.append(digit_of(w[i:i + 25]))
        i += 25
    return ds, w[i:]


def end_after(e, p, k):
    """The end after k signals; None at the first unusual answer, with the number of usual ones."""
    t = list(map(int, e))
    for i in range(k):
        if not signal(t, WORD[(p + i) % 5]):
            return None, i
    return "".join(map(str, t)), k


def epoch(w):
    """(digits, end, number of whole sweeps before the turn, the wall then)."""
    ds, e = split(w)
    p = PS[ds[-1][3:]] if ds else 0
    _, k = end_after(e, p, 1000)
    lo, hi = 0, 1                                     # the first n for which more than k signals leave the row
    while row_n(ds, hi)[1] <= k:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if row_n(ds, mid)[1] <= k else (lo, mid)
    sweeps = (hi - 1) // 15
    ds2, out = row_n(ds, 15 * sweeps)
    return ds, e, k, sweeps, carry.H + "".join(map(cells, ds2)) + end_after(e, p, out)[0]


def turn(w):
    """One sweep, run cell by cell.  The last cell of the block is 0: E there turns into D and D into E, A and F write 1 and
    go on in B, which has to come back as C; then the block is one copy longer."""
    t, q = list(map(int, w)), "F"
    while q != "B":
        q = {"E": "D", "D": "E", "A": "B", "F": "B"}[visit(t, q)]
    assert visit(t, q) == "C"
    return "".join(map(str, t))


def fresh():
    """The wall at step 4,492,849, the first visit of the head to the left end with one copy of the block (01101)."""
    left, right, q = [], [0], "A"                     # the tape left and right of the head, nearest cell last
    for _ in range(FIRST):
        w, m, q = TM[q, right.pop()]
        if m == 1:
            left.append(w)
            right = right or [0]
        else:
            right.append(w)
            right.append(left.pop() if left else 0)
    w = "".join(map(str, reversed(right)))
    assert q == "C" and not any(left) and w.startswith("001101" + carry.H)
    return w[6:].rstrip("0")


def epochs():
    w = fresh() + "0" * PAD
    for i in range(TURNS):
        ds, e, k, s, w1 = epoch(w)
        w = turn(w1)
        yield ds, e, k, s, w1, w


def bools(w):
    return "[" + ", ".join("true" if c == "1" else "false" for c in w) + "]"


def lean():
    E = list(epochs())
    total = sum(x[3] + 1 for x in E)
    low = sum(22 * x[3] * (x[3] - 1) for x in E)
    out = ["import Sweep", "", "/-! Generated by `py/epochs.py lean`; do not edit by hand.", "",
           "The 14 epochs of the present counter: from the fresh wall at step 4,492,849, `k` sweeps by arithmetic and one sweep in which",
           "the end of the wall is changed, 14 times.  Each line is checked by the kernel. -/", "",
           "namespace H30773.Signals", "", "open TM", ""]
    for i, (ds, e, k, s, w1, w) in enumerate(E):
        out += [f"def l{i} : List Nat := [{', '.join(str(int(d, 2)) for d in ds)}]", f"def e{i} : List Bool := {bools(e)}"]
    out += ["/-- The wall after the last turn; it does not begin with `H`. -/", f"def wEnd : List Bool := {bools(E[-1][5])}", ""]
    for i, x in enumerate(E):
        nxt = f"flat l{i + 1} e{i + 1}" if i + 1 < len(E) else "wEnd"
        out += [f"theorem t{i} : (epoch {x[3]} l{i} e{i}).bind turn = some ({nxt}) := by decide +kernel"]
    out += ["", "/-- An epoch and the turn after it. -/",
            "theorem both {k : Nat} {l : List Nat} {e w : List Bool} (h : (epoch k l e).bind turn = some w) (n : Nat) (R : Tape) :",
            "    ∃ m, 22 * (k * (k - 1)) ≤ m ∧ steps m (wall n (app (flat l e) R)) = some (wall (n + (k + 1)) (app w R)) := by",
            "  obtain ⟨w₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h",
            "  obtain ⟨a, ha, ea⟩ := epoch_sound k l e w₁ h1 n R",
            "  obtain ⟨b, hb, eb⟩ := turn_sound w₁ w h2 (n + k) R",
            "  exact ⟨a + b, Nat.le_trans ha (Nat.le_add_right ..), steps_seq trans ea eb⟩", "",
            f"/-- **The whole present counter**: from the fresh wall `flat l0 e0` behind a block of any length n, the machine reaches, after",
            f"exactly {total:,} sweeps and at least {low:,} steps, the wall `wEnd` behind a block that is",
            "longer by the number of sweeps.  It does not halt on the way. -/",
            "theorem present_counter (n : Nat) (R : Tape) :",
            f"    ∃ m, {low} ≤ m ∧ steps m (wall n (app (flat l0 e0) R)) = some (wall (n + {total}) (app wEnd R)) := by"]
    for i, x in enumerate(E):
        out.append(f"  obtain ⟨m{i}, b{i}, s{i}⟩ := both t{i} {'n' if i == 0 else '_'} R")
    chain = f"s{len(E) - 1}"
    for i in range(len(E) - 2, -1, -1):
        chain = f"steps_seq trans s{i} ({chain})"
    acc = "n"
    for x in E:
        acc = f"{acc} + ({x[3]} + 1)"
    out += [f"  have big := {chain}", f"  rw [show {acc} = n + {total} by omega] at big",
            "  exact ⟨_, by omega, big⟩", "", "end H30773.Signals"]
    print("\n".join(out))


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "run"
    if cmd == "table":
        for s in "bd":
            print(s, "  ".join(f"{d}>{e}" + (":" + o if o else "") for d, (e, o) in T[s].items()))
        for d in T["b"]:
            for p in range(5):
                e, o = feed(d, [WORD[(p + i) % 5] for i in range(40)])
                assert e == d and o == "".join(WORD[(PS[d[3:]] + i) % 5] for i in range(15))
        print("every digit, from every place of the word: 40 signals in, 15 out, and the digit is back")
    elif cmd == "run":
        n = low = 0
        for i, (ds, e, k, s, w1, w) in enumerate(epochs()):
            n += s + 1
            low += 22 * s * (s - 1)
            print(f"epoch {i}: {len(ds)} digits, the end answers {k} signals, {s} sweeps and a turn")
        print(f"{n} sweeps, more than {low:.3e} steps; the wall is then {len(w.rstrip('0'))} cells and begins {w[:44]}")
    elif cmd == "check":
        ws = [w for _, w in carry.walls(1e9)]
        ds, e = split(ws[0])
        for k, w in enumerate(ws):
            d2, out = row_n(ds, 15 * k)
            assert out == 0 and carry.H + "".join(map(cells, d2)) + e == w, k
        print(f"{len(ws)} walls of the machine, all as computed from the first one")
    elif cmd == "lean":
        lean()


if __name__ == "__main__":
    main()
