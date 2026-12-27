"""Does 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB follow the digit and exchange rules of
1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- (lean/Digits.lean)?  Runs both plain machines on small tapes.

States B, D here are C, F there.  Digit rule: random words of need >= 2 between fixed cells.  Moves at one digit: the cells
left of the blank cell under the head (state D), and what stands there when the head next leaves.
usage: python3 twin_rules.py     (under a second)
"""
import random

THIS, TWIN = "1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---", "1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB"
CELLS = {0: "1010", 1: "1000", "T": "101"}
LEFT, RIGHT = "0110100", "1011"
# cells left of the head -> the cells and exits (tape between LEFT and RIGHT) of the Lean lemma
MOVES = [("T1", "010", "0110", "B"), ("T2", "011", "0010", "B"), ("T3", "001", "0101", "D"), ("b", "0101", "01000", "D"),
         ("T1 h", "01001", "010101", "D"), ("T2 h", "01101", "001010", "D"), ("T3 h", "00101", "001000", "D"),
         ("b h", "010101", "0101000", "D"), ("b z", "01010", "010110", "B"), ("T1 z", "0100", "01010", "B"),
         ("T2 z", "0110", "01110", "B"), ("T3 z", "0010", "00110", "B"), ("0111", "0111", "01010", "D"),
         ("0111 h", "011101", None, "HALT")]


def need(w):
    n = 1
    for y in reversed(w):
        n = (n + 2) // 3 if y == "T" else 2 * n - 1 + y
    return n


def dec(w):
    c, out = 1, []
    for y in w:
        out.append(y if y == "T" else y ^ (c & 1))
        c = 3 * c if y == "T" else (c + 1 - y) // 2
    return out


def run(machine, q, tape, h, stop, limit=10**6):
    """Run until stop(state, head, cells): (state, tape), or ("HALT", tape)."""
    rows, t = machine.split("_"), list(tape)
    for _ in range(limit):
        x = rows["ABCDEF".index(q)][3 * int(t[h]):][:3]
        if x == "---":
            return "HALT", "".join(t)
        t[h] = x[0]
        h += 1 if x[1] == "R" else -1
        q = x[2]
        if stop(q, h, t):
            return q, "".join(t)
    return "limit", "".join(t)


def move(machine, b, d, cells, want):
    a = len(LEFT)
    end = a + len(cells) + 1
    goal = LEFT + (want or "") + RIGHT
    for exit_state, name in ((b, "B"), (d, "D")):
        q, t = run(machine, d, LEFT + cells + "0" + RIGHT, end - 1,
                   lambda q, h, t: q == exit_state and (h == end if name == "B" else t[h] == "0" and "".join(t) == goal), 60)
        if q == "HALT" or q == exit_state and (want is None or t == goal):
            return name if q != "HALT" else q
    return "other"


def main():
    random.seed(1)
    for name, m, b, d in (("this machine", THIS, "B", "D"), ("the twin", TWIN, "C", "F")):
        good = total = 0
        while total < 300:
            w = [random.choice([0, 1, "T"]) for _ in range(random.randint(1, 8))]
            if need(w) < 2:
                continue
            total += 1
            left = LEFT + "0"
            got = run(m, b, left + "".join(CELLS[y] for y in w) + RIGHT, len(left), lambda q, h, t: q == d and h == len(LEFT))
            good += got == (d, left + "".join(CELLS[y] for y in dec(w)) + RIGHT)
        differ = [k for k, cells, want, how in MOVES if move(m, b, d, cells, want) != how]
        print(f"{name}: digit rule {good} of {total}; moves that differ from the Lean lemmas: {differ or 'none'}")
        print("   0111 leaves in state", {"B": b, "D": d}["B" if move(m, b, d, '0111', '01010') == "B" else "D"])


if __name__ == "__main__":
    main()
