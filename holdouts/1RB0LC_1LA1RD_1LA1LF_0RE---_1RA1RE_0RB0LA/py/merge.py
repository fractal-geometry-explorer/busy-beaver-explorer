"""merge.py : two walls at the mark 0 0 0 1 of the right end (lean/Merge.lean), compared with the machine

    python3 merge.py                a few seconds

A row 0 2 0 2 ... 0 2 0 0 0 1 1 ... 1, which one wall leaves of tokens 1, gets two walls together, in both ways in which the pairs can lie.  When the walls have
passed the mark there must be one wall, and the tokens behind it must be those of `right_line` and `other_line`.  Then the row is visited until it has no
wall any more: only in the right line it must have no three tokens 0 in line with a wall that is sent behind the next token.
"""
from right_end import front, pieces, text, trip
from trip_rules import token

PAIRS, ONES = 12, 12


def visit(row):
    return pieces(text(trip(row)))


def in_line(tokens):
    return all(any(tokens[i:i + 3]) for i in range(0, len(tokens) - 2, 2))


def main():
    for name, first, last in (('right line', [], [0, 0, 0, 1]), ('other line', [2], [3, 0, 0, 0, 0])):
        for pairs in range(2, PAIRS):
            for ones in range(6, ONES):
                row = first + [0, 2] * pairs + [0, 0, 0] + [1] * ones + [0]
                for _ in range(2):
                    row = pieces(text(front(row)))
                left = [0, 2] * (pairs + len(first)) + last
                while row[:len(left)] != left:
                    assert len(row) < 200, f'{name}, {pairs} pairs: other tokens'
                    row = visit(row)
                assert sum(not token(piece) for piece in row) == 1, 'more than one wall'
                while not all(map(token, row)):
                    row = visit(row)
                assert in_line(row[1:]) == (not first), 'clean or not is wrong'
        print(f'{name}: {(PAIRS - 2) * (ONES - 6)} rows, one wall is left, then the end is {"dirty" if first else "clean"}')


if __name__ == '__main__':
    main()
