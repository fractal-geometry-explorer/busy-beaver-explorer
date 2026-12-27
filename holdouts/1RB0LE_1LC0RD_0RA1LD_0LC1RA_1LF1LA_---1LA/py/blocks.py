"""How many blocks of the main run a round uses up, against the length of the tail.

usage: blocks.py words N        the largest number over all tails of at most N cells and all m mod 3
       blocks.py orbit ROUNDS   the largest number along the run from blank tape

A round of `0^inf E> 1 00 1^m T` turns the main run into k = m // 3 blocks `011`; the map proved in lean/RoundMap.lean
(`run`) works on two finite words over that stack.  This is the same program with a count of the blocks it takes.
lean/BlocksLast.lean proves that a round can halt only after it has taken all k.
"""
import itertools
import sys

TABLE = "1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA".split("_")


def middle(k, m3, tail, limit=10**7):
    """(blocks taken, remaining blocks J, the word R of `A> 1 0 R`), or None if the k blocks run out."""
    left, right, q, k0, low = [0, 1, 0, 1], list(reversed([1] * m3 + tail)), 0, k, k
    for _ in range(limit):
        b = right.pop() if right else 0
        if q == 0 and b == 1 and not (right and right[-1]) and left == [0, 1, 1] * (len(left) // 3):
            return k0 - low, k + len(left) // 3, list(reversed(right[:-1]))
        write, move, new = TABLE[q][3 * b:3 * b + 3]
        assert write != "-", "a halt over the blocks"
        q = ord(new) - 65
        if move == "R":
            left.append(int(write))
            continue
        right.append(int(write))
        if left:
            right.append(left.pop())
        elif q in (4, 5):               # E or F runs through all blocks and comes back as `0 D>`
            left, q = [0], 3
        elif k == 0:
            return None
        else:
            k -= 1
            low = min(low, k)
            left = [0, 1]
            right.append(1)
    raise RuntimeError("no end of the round within the limit")


def words(n_max):
    for n in range(1, n_max + 1):
        best = max((middle(1000, r, [0, *w])[0], "0" + "".join(map(str, w)), r)
                   for w in itertools.product((0, 1), repeat=n - 1) for r in range(3))
        print(f"tails of {n} cells: at most {best[0]} blocks, first reached by {best[1]} with m mod 3 = {best[2]}")


def orbit(rounds):
    m, tail, worst, longest = 11, [0, 1, 1], 0, 0
    for _ in range(rounds):
        used, j, r = middle(m // 3, m % 3, tail)
        ones = next((i for i, c in enumerate(r) if not c), len(r))
        m, tail = 4 * j + ones, r[ones:]
        while tail and not tail[-1]:
            tail.pop()
        worst, longest = max(worst, used), max(longest, len(tail))
    print(f"{rounds} rounds: at most {worst} blocks taken in a round, longest tail {longest} cells, m has {m.bit_length()} bits")


if __name__ == "__main__":
    {"words": words, "orbit": orbit}[sys.argv[1]](int(sys.argv[2]))
