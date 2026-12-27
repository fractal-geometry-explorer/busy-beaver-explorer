"""meeting_words.py : what a wall does with empty tokens in its way (lean/Meetings.lean, lean/BadMeetings.lean).

    python3 meeting_words.py                 about 1 minute; the runs up to arrival 30000 at the left end
    python3 meeting_words.py 171000          about 4 minutes; as far as lean/BadMeetings.lean goes
    python3 meeting_words.py 171000 table    print the rows for lean/BadMeetings.lean

A word of tokens t_(3j+2), written as the numbers j, stands behind a wall; the tape to its right is unknown.  The machine runs
on the word alone.  When the head leaves it on the right, it comes back from there in the same state (one visit to the rest).
1. The rule of Meetings.lean (`left`, `final`, `lead`) on random words without a bad meeting, and on the words in the runs.
2. The bad meetings in the runs of X(0, M, b), b = 41 and 66: how many begin with a word after which one wall is left,
   whatever follows.  Each of these words is a row of the table in lean/BadMeetings.lean.
"""
import os
import random
import re
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache

from bad_meetings import build, meetings
from round_rule import HERE

TABLE = '1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA'.split('_')
STEP = {(q, a): (int(TABLE[q][3 * a]), 1 if TABLE[q][3 * a + 1] == 'R' else -1, ord(TABLE[q][3 * a + 2]) - 65)
        for q in range(6) for a in (0, 1) if TABLE[q][3 * a] != '-'}
WALL, SHIFT, ENTRY = [0, 1, 0, 1, 1, 0], [0, 1, 0], [0, 1, 1]
MOST = 20000                        # steps in one visit, as in lean/BadMeetings.lean
SHOWN = 40                          # tokens of a word that c/meetings.cpp lists at most


def tokens(js):
    return [c for j in js for c in [0, 1] * (3 * j + 2) + [0]]


def ahead(w):
    return [0, 1, 0, 0] + [1, 0] * (3 * w)


def visit(word, visited=0):
    """the word after one visit, and the number of visits to the rest; None if the head leaves the word in another way"""
    tape, p, q, seen = ENTRY + word, 3, 0, 0
    for _ in range(MOST):
        if q == 0 and tape[p:] == (SHIFT if seen else []) and tape[p - 3:p] == ENTRY:
            tape, p, seen = tape[:p - 3], p - 4, seen + 1
        elif p == len(tape) or (q, tape[p]) not in STEP:
            return None
        else:
            tape[p], move, q = STEP[q, tape[p]]
            p += move
        if p < 0:
            tape = SHIFT + tape
            if q or seen and tape[-3:] != SHIFT:
                return None
            return (tape[:-3] if seen else tape), seen
    return None


def follow(word, visits):
    seen = 0
    for _ in range(visits):
        out = visit(word)
        if out is None:
            return None
        word, seen = out[0], seen + out[1]
    return word, seen


def rule(word):
    """tokens left behind, the token x the wall stands in front of (None: it is ahead) and the last token, or None if there
    is a bad meeting; the word has an even number of tokens"""
    x, pairs, last = word[0], list(zip(word[1:-1:2], word[2:-1:2])), word[-1]
    out = []
    for y, z in pairs:
        if x is None and y == z == 0:
            return None
        out += [0, y] if x is None else [x, y + 1]
        x = z - 1 if z else None
    return out, x, last


def test_rule(word):
    want = rule(word)
    if want is None:
        return None
    out, x, last = want
    n = len(word) // 2 - 1
    front = ahead(last) if x is None else WALL + tokens([x, last])
    return follow(WALL + tokens(word), n) == (tokens(out) + front, n + (x is None))


def pieces(tape):
    """tokens before the one wall that is ahead in front of w >= 1 or of 0 and a token that is not empty; w; tokens after"""
    text = ''.join(map(str, tape))
    m = re.fullmatch(r'((?:(?:010101)*01010)*)0100((?:101010)*)((?:(?:010101)*01010)*)', text)
    if not m:
        return None
    before, w, after = m[1], len(m[2]) // 6, m[3]
    before, after = ([len(x) // 6 for x in re.findall(r'(?:010101)*01010(?!1)', y)] for y in (before, after))
    if w == 0 and (not after or after[0] == 0):
        return None
    return before, w, after


def one_wall(word, visits=40):
    """visits, visits to the rest and pieces, once one wall is left"""
    tape, seen = ahead(0) + tokens(word), 0
    for n in range(1, visits + 1):
        out = visit(tape)
        if out is None:
            return None
        tape, seen = out[0], seen + out[1]
        found = pieces(tape)
        if found:
            return (n, seen) + found
    return None


@lru_cache(None)
def beginning(word):
    """the shortest beginning after which one wall is left, whatever follows"""
    return next(((word[:m], end) for m in range(1, len(word) + 1) if (end := one_wall(word[:m]))), None)


def main():
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(2) as pool:
        exe = build(directory)
        words = [tuple(q + 1 for q in x[3]) for found in pool.map(lambda b: meetings(exe, b, last), (41, 66)) for x in found]
    begins = [beginning(w[2:]) for w in words]
    table = sorted(dict(filter(None, begins)).items(), key=lambda x: (len(x[0]), x[0]))
    rows = [f'  ({list(w)}, {", ".join(map(str, end))})' for w, end in table]
    if sys.argv[2:] == ['table']:
        return print(',\n'.join(rows))
    random.seed(8)
    sample = [[random.choice((0, 0, 0, 1, 1, 2, 3)) for _ in range(2 * random.randint(2, 10))] for _ in range(4000)]
    cuts = {w[i:i + n] for w in set(words) for i in range(len(w) - 3) for n in (4, 6, 10, 16) if i + n <= len(w)}
    for name, some in (('random words', sample), ('pieces of the words in the runs', cuts)):
        got = Counter(test_rule(w) for w in some)
        print(f'1. {name}: the rule holds for {got[True]}, fails for {got[False]}; {got[None]} have a bad meeting')
        assert got[True] and not got[False]
    print(f'2. {len(words)} bad meetings in the runs; {sum(x is not None for x in begins)} begin with one of {len(table)} words '
          'after which one wall is left')
    slips = Counter(end[0] - end[1] for w, end in filter(None, begins))
    print(f'   visits that the rest falls back by, how often: {sorted(slips.items())}')
    short = sum(x is None and len(w) < SHOWN for w, x in zip(words, begins))
    print(f'   of the others {short} are close to the next wall or to the right end')
    with open(os.path.join(HERE, '..', 'lean', 'BadMeetings.lean')) as f:
        lean = f.read()
    print(f'   rows that are not in lean/BadMeetings.lean: {[row for row in rows if row not in lean]}')
    assert all(row in lean for row in rows)


if __name__ == '__main__':
    main()
