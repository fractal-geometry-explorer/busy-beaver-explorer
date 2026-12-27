"""Which left tapes can stand in front of the big counter, and which of them can be reached.

At the start of each epoch the tape is  P 1^x A>  with a huge x and a short word P in front.  The next word depends only
on P and on r = (x + 1) mod 3.  A word is written as a stack of levels (n, m), each standing for  1^n 0 (10)^m .

Every step claimed here is replayed on the plain machine.  That the pattern holds beyond the cases replayed is an
extrapolation, not a proof.  Run without arguments: about ten seconds.
"""
import random
import re

import halting_left

TABLE = [[(int(r[0]), 1 if r[1] == "R" else -1, ord(r[2]) - 65) if r[0] != "-" else None
          for r in (row[:3], row[3:])] for row in halting_left.TM.split("_")]
ACTIVE = re.compile(r"(1+)((?:01)*)$")


def run(tape, bound):
    """Start in state A right of `tape`; stop when A is again on blank tape at the right end and the tape is
    word 1^n (01)^m with n > bound.  Returns (word, n), or None if the machine halts."""
    pad = 8
    cells = bytearray(pad) + bytearray(int(c) for c in tape)
    pos, state = len(cells), 0
    while True:
        if pos == len(cells):
            if state == 0 and pos > pad + len(tape):
                text = "".join(map(str, cells)).strip("0")
                active = ACTIVE.search(text)
                if len(active[1]) > bound:
                    return text[:active.start()], len(active[1])
            cells.append(0)
        rule = TABLE[state][cells[pos]]
        if rule is None:
            return None
        cells[pos], move, state = rule
        pos += move
        assert pos > 0, "the padding on the left is too small"


def after(word, r, units=100):
    """The word after `word` when the counter has remainder r, and c with x' = 2 * units + c; None for a halt."""
    result = run(word + "1" * r + "01" * units, units)
    return result and (result[0], result[1] - 2 * units)


def grow(word, x):
    """The exact epoch map (word, x) -> (word', x'), for a counter x of any size that is large next to the word."""
    q, r = divmod(x - 2, 3)
    result = after(word, r)
    return result and (result[0], 2 * (5 * q + 2) + result[1])


def text_of(stack):
    return "".join("1" * n + "0" + "10" * m for n, m in stack)


def stack_of(word):
    """Levels of a word that starts with 1 and ends with 0; a single 1 above the bottom belongs to the level below."""
    runs = [len(piece) for piece in word[:-1].split("0")] if word else []
    stack = []
    for i, n in enumerate(runs):
        if n == 1 and i:
            stack[-1][1] += 1
        else:
            stack.append([n, 0])
    return [tuple(level) for level in stack]


def before(stack):
    """One stack from which the machine reaches `stack`, and the remainder that leads there.

    A step with remainder 0 takes a unit from the top level; with remainder 2 the top level (n, m), n >= 3, becomes
    (n-3, m+7).  When the top level is (2, m) or (0, m), it is rebuilt with 6 units and the level below is changed as
    well: like a top level under remainder 2 for (2, m), and by one unit for (0, m).  This goes on downwards."""
    out, change, rebuilt = [], None, False
    for i, (n, m) in enumerate(stack):
        offset = 10 if i == 0 or rebuilt else 6
        if i == 0:
            rebuilt = m == 6 and n >= 4 and n % 2 == 0
        elif change == "trip":
            rebuilt = m == 6 and n % 2 == 0 and n + offset >= 14
        else:
            rebuilt = m == 6 and n % 2 == 1 and n >= 7
        if rebuilt:
            if i == 0:
                out = [(1, (n - 6) // 2)] if n > 4 else []     # (4, 6) comes from nothing
            else:
                out.append((2, (n + offset) // 2) if change == "trip" else (0, (n - 5) // 2))
            change = "trip"
        else:                                                  # the levels below this one stay as they are
            out = stack[:i]
            out.append((n + 3, m - 7) if m >= 7 else (n, m + 1))
            change = "trip" if m >= 7 else "unit"
    return out, 2 if change == "trip" else 0


def checked_before(stack):
    previous, r = before(stack)
    result = after(text_of(previous), r)
    assert result and result[0] == text_of(stack), (previous, r, stack, result)
    return previous, r


def way(stack):
    """Remainders that lead from the empty word to `stack`, every step replayed on the machine."""
    remainders = []
    while stack:
        stack, r = checked_before(stack)
        remainders.append(r)
    return remainders[::-1]


def start_for(remainders):
    """A counter x such that the run from 1^x on otherwise blank tape shows these remainders."""
    # x' = 10 q + c with q = (x - 2) // 3, so the digits of x in base 3 are found one at a time.
    slope, x, word, constants = 1, 0, "", []
    for r in remainders:
        word, c = after(word, r)
        constants.append((r, 4 + c))
    for r, c in reversed(constants):
        # want x with (x - 2) % 3 == r and 10 * ((x - 2) // 3) + c == the counter found so far, modulo slope
        q = (x - c) * pow(10, -1, slope) % slope
        x, slope = 3 * q + r + 2, 3 * slope
    return x % slope + slope


def reachable(limit):
    seen, queue = {""}, [""]
    for word in queue:
        for r in range(3):
            result = after(word, r)
            assert result, ("halt", word, r)
            if len(result[0]) <= limit and result[0] not in seen:
                seen.add(result[0])
                queue.append(result[0])
    return seen


def random_stack(rng):
    stack = [(rng.randint(1, 14), rng.randint(0, 20))]
    stack += [(rng.choice([0, 2, 3, 4, 5, 6, 7, 8, 9]), rng.randint(0, 20)) for _ in range(rng.randint(0, 6))]
    return stack + [(rng.randint(4, 30), 6) for _ in range(rng.randint(0, 6))]


def main():
    rng = random.Random(1)

    for word in ("", "11110101010101010", "111001010"):
        for x in range(60, 72):
            assert run(word + "1" * x, x) == grow(word, x)
    print("epoch map: agrees with direct runs for 3 words and 12 counters each")

    print(f"words of at most 40 cells, all remainders: {len(reachable(40))}, no halt")

    small = [[(n, m)] for n in range(1, 13) for m in range(13)]
    lengths = [len(way(stack)) for stack in small]
    print(f"all {len(small)} one-level words with n, m <= 12: reached, in at most {max(lengths)} epochs")

    print(f"three levels [(3, 3), (2, 0), (3, 0)]: reached in {len(way([(3, 3), (2, 0), (3, 0)])):,} epochs")

    stack = [(5, 2), (2, 1)]
    remainders = way(stack)
    x = start_for(remainders)
    word, counter = "", x
    for r in remainders:
        assert (counter - 2) % 3 == r
        word, counter = grow(word, counter)
    assert word == text_of(stack)
    print(f"two levels {stack}: reached in {len(remainders)} epochs from 1^x with x of {len(str(x))} digits")

    count = 1000
    for _ in range(count):
        checked_before(random_stack(rng))
    print(f"{count} random stacks of up to 13 levels: the step back is right")

    for _ in range(100):
        word, epochs = text_of(random_stack(rng)), 0
        levels = len(stack_of(word))
        while word:
            word, epochs = after(word, 1)[0], epochs + 1
        assert epochs <= levels + 1
    print("100 random stacks: remainder 1 again and again leads to the empty word")

    # The left tape that halts, without the 9 cells next to the head, which the counter replaces.
    halting = "".join(map(str, reversed(halting_left.left_cells()[9:]))).lstrip("0").rstrip("1")
    stack = stack_of(halting)
    assert text_of(stack) == halting
    for units in (50, 100, 301):
        assert after(halting, 2, units) is None
    print(f"halting word: {len(halting)} cells, {len(stack)} levels; halts with 50, 100 and 301 units behind it")
    for _ in range(20):
        stack, _ = checked_before(stack)
    print("20 steps back from it are right")


if __name__ == "__main__":
    main()
