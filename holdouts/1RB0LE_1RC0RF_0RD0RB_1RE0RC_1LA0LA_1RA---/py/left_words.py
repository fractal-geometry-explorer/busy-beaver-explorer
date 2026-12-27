"""Finds the words of lean/LeftTable.lean: the words before the first long gap, closed under a trip with 1 or 3 zeros left.

A trip (`wrun` in lean/Walls.lean) turns a word A into another word.  If that has a gap of at least 13 zeros, only the part before the
first such gap is kept, otherwise the zeros at its end are dropped.  Starts from the word of cycle 13 without its last gap.

usage: python3 left_words.py      (prints the 83 words with the two entries of the table, and the largest number of pairs used up)
"""
import re

T = "1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---"
SEED = "1100011100000111011100011101110111011100000111"


def wrun(word, zeros, limit=4000):
    l, f, q, n, low = [int(c) for c in word] + [0] * zeros + [1, 0, 1, 1, 1, 0], [1], 0, 0, 0
    for _ in range(limit):
        if not f:
            if q == 3:
                return "".join(map(str, l)), -low
            if q == 2:
                n, q = n + 1, 0
                f.append(l.pop() if l else 0)
                continue
            n -= 1
            low = min(low, n)
            f += [0, 1]
        k = 6 * q + 3 * f.pop()
        if T[k] == "-":
            raise SystemExit("halt: %s with %d zeros" % (word, zeros))
        q = ord(T[k + 2]) - 65
        if T[k + 1] == "R":
            l.append(int(T[k]))
        else:
            f += [int(T[k]), l.pop() if l else 0]
    raise SystemExit("no end within %d steps: %s with %d zeros" % (limit, word, zeros))


def split(w):
    m = re.search("0{13,}(?=1)", w)
    if m:
        return len(w) - m.end(), len(m[0]), w[: m.start()]
    a = w.rstrip("0")
    return 0, len(w) - len(a), a


def main():
    table, todo, used = {}, [SEED], 0
    while todo:
        a = todo.pop()
        if a in table:
            continue
        rows = []
        for s in (1, 3):
            w, u = wrun(a, s)
            used = max(used, u)
            rows.append(split(w))
            todo.append(rows[-1][2])
        table[a] = rows
    words = sorted(table, key=lambda w: (len(w), w))
    index = {w: i for i, w in enumerate(words)}
    for w in words:
        print(index[w], w, [(x, g, index[a]) for x, g, a in table[w]])
    print("%d words, at most %d pairs used" % (len(words), used))


if __name__ == "__main__":
    main()
