"""Is the right end of the tape safe for every tape in front of it?  Checks three left tapes for
1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC.

The last 40 cells of the visited tape after step 26,891,824 are END.  Each test puts a left tape directly in front of the last n
cells of END, with blank tape on both sides, and starts the head in state D on the last cell of the left tape.  Whenever the head
is 60 cells from the last visited cell after a visit to the last 14 cells, those 14 cells are read.  In the machine's own run
they are always one of the 13 words of LIST from step 2,618 on (part 1).  The left tapes were found by c/escape.cpp.

usage: python3 -B right_end.py            (under a minute)
"""
MACHINE = "1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC"
END = "1011011011011010101101101010110110101101"
LIST = set("""01010101101101 01011011010101 01011011101101 01101010101101 01101101101101 10101011011101 10101101101101 10110101101101 10110110101101 11010101101101 11011011010101 11011011101101 11101101101101 """.split())
LEFT = {
    21: "00000000000000000011010111111101111110101111",
    27: "011111110101111001001011111110111110111110011111111011011111110110111011011111101010101011111111111111111111111111011101111011111110110110110101011101101101101101101101101010101101101101101101101010110101010110110110101000110110110110110110110110101011010101101111011011011011011010101111101101101101101101101101010110110110110110101011101101101010111011011011011011011011010101101010101011011011010101101101101101101101101101010011101101101101101101101101010110110110110101011111101101101101101101101010111111010101101010110110110110110110110101011010110110110110110110110110101011011011011011011011010100",
    30: "11011011011011010101101101101101101101101010110110101011011011011011011011010101010110110110110110110110101011011011011011011011010101101101101101101101101101010110110110110110110110110101011011011011010101101101101101101101010110110110110110110110101011101101101101101101101101010111011011011011011011010101111011011010101101101010110110110110110110110101011011011011011011011011010101101101101101101101101101010110110110110110110110101011010101101010010",
}
TABLE = [[None if row[i] == "-" else (int(row[i]), 1 if row[i + 1] == "R" else -1, "ABCDEF".index(row[i + 2])) for i in (0, 3)]
         for row in MACHINE.split("_")]


def run(tape, pos, state, steps):
    """Yield (step, word) at every reading, then the outcome."""
    room = 200000
    cells = bytearray(room) + bytearray(int(c) for c in tape) + bytearray(room)
    pos += room
    top = room + len(tape) - 1
    near = False
    for n in range(steps):
        rule = TABLE[state][cells[pos]]
        if rule is None:
            yield n + 1, "HALT"
            return
        cells[pos], move, state = rule
        pos += move
        if pos > top:
            top = pos
        if pos > top - 14:
            near = True
        elif near and pos <= top - 60:
            near = False
            yield n + 1, "".join(map(str, cells[top - 13:top + 1]))


def main():
    assert len(LIST) == 13
    words = [(n, w) for n, w in run("0", 0, 0, 27000000)]
    late = [w for n, w in words if n >= 2618]
    print(f"own run, 27,000,000 steps: {len(words)} readings, {sum(w not in LIST for w in late)} of {len(late)} from step 2,618 on outside the list")
    for size, left in LEFT.items():
        first = None
        for n, w in run(left + END[-size:], len(left) - 1, 3, 3000000):
            if w == "HALT":
                print(f"{size} cells of the end behind a left tape of {len(left)} cells: halts at step {n:,}")
                break
            if w not in LIST and first is None:
                first = n, w
                print(f"{size} cells of the end behind a left tape of {len(left)} cells: reads {w}, not in the list, at step {n:,}")


if __name__ == "__main__":
    main()
