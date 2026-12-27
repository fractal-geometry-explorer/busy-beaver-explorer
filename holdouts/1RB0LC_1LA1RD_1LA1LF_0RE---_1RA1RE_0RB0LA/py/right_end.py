"""right_end.py : what one visit of the head does to the right end of the tape (lean/RightEnd.lean).

    python3 right_end.py            about 15 seconds; the runs up to arrival 30000 at the left end
    python3 right_end.py 171000     about 3 minutes; as far as the table in lean/RightEnd.lean goes
    python3 right_end.py 171000 table    print the rows for lean/RightEnd.lean

Rows of tokens and walls are written as in trip_rules.py.  Behind the last piece the tape is blank, and a row may end with cells
that are no piece, ('?', cells).  `trip` and `front` are the rules of trip_rules.py as long as these can be applied; what is
left is a short ending, and there the machine itself is run on that ending.  The endings that come up are the table.
1. One wall in front of tokens 1 ... 1 0 at the end: the closed form of `arrive_some` and `arrive_none`, by running the machine.
2. The last 200 cells at each arrival in the runs of X(0, M, b), b = 41 and 66 (c/tails.cpp): from each tape the rules and the
   table must give the last 120 cells of the next one after at most 12 visits, since the head can go back early at the left end; none if only cells further to the left have changed.
"""
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

import trip_rules as rules
from meeting_words import visit
from round_rule import HERE
from trip_rules import H, N0, U, Unknown, token

FAR = [0] * 200                     # blank tape, more than the head ever crosses in one visit
IN_FRONT = ('N', 1)                 # the wall that is put in front of an ending for `front`; it leaves 0 1
LEFT_BY_IT = '0101001010101010'     # 0 1 without the last cell, which belongs to what `front` leaves
WINDOW, TRIPS = 24, 12              # pieces of a tape that are followed, visits between two arrivals
PIECES = [(re.compile(r'((?:010101)*)01010(?=0)'), None), (re.compile(r'0100((?:101010)*)(?=0)'), 'N'),
          (re.compile(r'010110110()'), 'H'), (re.compile(r'01011010((?:101010)*)(?=0)'), 'G'),
          (re.compile(r'010110((?:010101)+)0(?=0)'), 'J'), (re.compile(r'010110()(?=0)'), 'U')]
memo = {}                           # (which rule, cells of the ending) -> cells afterwards, None if the head leaves otherwise


def text(row):
    """the cells of a row up to the last 1"""
    return ''.join(x[1] if not token(x) and x[0] == '?' else ''.join(map(str, rules.cells([x]))) for x in row).rstrip('0')


def pieces(cells):
    row, i, blank = [], 0, cells + '0' * 8
    while i < len(cells):
        for pattern, kind in PIECES:
            m = pattern.match(blank, i)
            if m and m.end() <= len(cells) + 4:
                row.append(len(m[1]) // 6 if kind is None else (kind, len(m[1]) // 6))
                i = m.end()
                break
        else:
            return row + [('?', cells[i:])]
    return row


def run(name, cells):
    if name == 'trip':
        got = visit([int(c) for c in cells] + FAR)
        return got and ''.join(map(str, got[0])).rstrip('0')
    got = visit(rules.cells([IN_FRONT]) + [int(c) for c in cells] + FAR)
    got = got and ''.join(map(str, got[0])).rstrip('0')
    return got[len(LEFT_BY_IT):] if got and got.startswith(LEFT_BY_IT) else None


def known(row, need=1):
    """the row starts with so many pieces, and something is behind them"""
    if len(row) <= need or any(not token(x) and x[0] == '?' for x in row[:need]):
        raise Unknown('right end')


def behind(row):
    """the row without the walls U in front; its first piece is known"""
    i = next((i for i, x in enumerate(row) if x != U), len(row))
    known(row[i:])
    return row[i:]


def crashes(row):
    row = behind(row)
    return row[0] == N0 and not rules.takes(behind(row[1:])) and not crashes(row[1:])


def two_tokens(row, first=None):
    known(row, 2)
    return rules.two_tokens(row, first)


def crash(row):
    known(row + [0])
    return rules.crash(row)


def by_table(name):
    def wrap(rule):
        def either(row):
            try:
                return rule(row)
            except Unknown:
                cells = text(row)
            if (name, cells) not in memo:
                memo[name, cells] = run(name, cells)
            if memo[name, cells] is None:
                raise Unknown('right end')
            return pieces(memo[name, cells])
        return either
    return wrap


@by_table('trip')
def trip(row):
    known(row)
    x, rest = row[0], row[1:]
    if token(x):
        return [x] + trip(rest)
    kind, w = x
    if kind in 'HG':
        return [0, 0, 0 if kind == 'H' else ('N', w)] + rest
    if kind == 'J':
        return [w, 0] + crash(rest)
    if kind == 'N':
        if rules.takes(behind(rest)) or w or crashes(rest):
            return [0, w] + front(rest)
        _, b, row = two_tokens(trip(rest), 0)
        row = crash(row)
        for _ in range(b):
            row = front(row)
        return [b + 1] + row
    if rest[0] == N0 and crashes(rest):
        _, b, row = two_tokens(trip(rest[1:]), 0)
        return [1, 0, ('N', b)] + row
    a, b, row = two_tokens(trip(rest))
    return [a, b + 1] + front(row)


@by_table('front')
def front(row):
    if rules.takes(behind(row)):
        return [U] + rules.take(row)
    if row[0] == U and crashes(row):
        return [U] + front(row[1:])
    if row[0] == N0:
        row = front(row[1:])
        known(row)
        return [('G', row[0][1])] + row[1:] if not token(row[0]) and row[0][0] == 'N' else [N0] + row
    _, b, row = two_tokens(trip(row), 0)
    return [('N', b)] + row


def one_wall():
    """a wall in front of x y 1^k 0 or of 1^k 0, and the visits until only tokens are left"""
    left = [0, 2]
    cases = [([U, x, y] + [1] * k + [0], k + 5, [x, y + 1] + left * (k + 1)) for x in range(4) for y in range(4) for k in range(6)]
    cases += [([('N', w)] + [1] * k + [0], k + 4, [0, w] + left * k) for w in range(4) for k in range(6)]
    for row, visits, want in cases:
        cells = text(row)
        for _ in range(visits):
            cells = run('trip', cells)
        assert cells == text(want + [0, 0, 0, 1, 0]), row
    return len(cases)


def end_of(tape):
    """the last pieces of a tape, from a token on"""
    for m in re.finditer('(?<=0)(?=0)', tape):
        row = pieces(tape[m.start():])
        if len(row) > 4 and (token(row[-1]) or row[-1][0] != '?' or len(row[-1][1]) < 80):
            break
    row = row[-WINDOW:]
    return row[next(i for i, x in enumerate(row) if token(x)):]


def follow(tapes):
    """how often the last 120 cells become those of the next arrival, by the visits that this takes, or only the last 40, or
    not even these (None); and the endings used"""
    memo.clear()
    count = Counter()
    for tape, after in zip(tapes, tapes[1:]):
        if after == tape:
            count['same'] += 1
            continue
        rows = [end_of(tape)]
        while len(rows) <= TRIPS and not after.endswith(text(rows[-1])[-120:]):
            rows.append(pieces(text(trip(rows[-1]))))
        if len(rows) <= TRIPS:
            count[len(rows) - 1] += 1
        else:
            count['only 40 cells' if any(after.endswith(text(row)[-40:]) for row in rows) else None] += 1
    return count, {key: cells for key, cells in memo.items() if cells is not None}


def table_rows(found):
    """the rows for lean/RightEnd.lean: the cells as a binary number behind a leading 1"""
    order = sorted(found.items(), key=lambda x: (x[0][0] == 'front', len(x[0][1]), x[0][1]))
    return {name: [f'  (0b1{a}, 0b1{b})' for (kind, a), b in order if kind == name] for name in ('trip', 'front')}


def main():
    last = sys.argv[1] if len(sys.argv) > 1 else '30000'
    if sys.argv[2:] != ['table']:
        print(f'1. one wall in front of 1 ... 1 0: {one_wall()} cases agree with the closed form')
    found = {}
    with tempfile.TemporaryDirectory() as directory, ProcessPoolExecutor() as pool:
        exe = os.path.join(directory, 'tails')
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, os.path.join(HERE, '..', 'c', 'tails.cpp')], check=True)
        runs = [subprocess.Popen([exe, b, last], stdout=subprocess.PIPE, text=True) for b in ('41', '66')]
        for b, process in zip((41, 66), runs):
            tapes = process.communicate()[0].split()
            parts = list(pool.map(follow, [tapes[i:i + 5001] for i in range(0, len(tapes) - 1, 5000)]))
            count = sum((c for c, _ in parts), Counter())
            for _, endings in parts:
                found.update(endings)
            if sys.argv[2:] != ['table']:
                print(f'2. b = {b}: {len(tapes) - 1} times from one arrival to the next; the last 200 cells stay the same {count.pop("same")} times; '
                      f'not explained: {count.pop(None, 0)}; '
                      f'explained for the last 40 cells only: {count.pop("only 40 cells", 0)}; visits otherwise: {dict(sorted(count.items()))}')
    rows = table_rows(found)
    if sys.argv[2:] == ['table']:
        return print(*(f'{name}\n' + ',\n'.join(rows[name]) for name in rows), sep='\n')
    with open(os.path.join(HERE, '..', 'lean', 'RightEnd.lean')) as f:
        lean = f.read()
    missing = [row for name in rows for row in rows[name] if row not in lean]
    print(f'   endings: {len(rows["trip"])} for a visit, {len(rows["front"])} behind a wall; not in lean/RightEnd.lean: {missing}')
    assert not missing


if __name__ == '__main__':
    main()
