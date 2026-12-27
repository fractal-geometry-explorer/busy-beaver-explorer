"""wall_states.py : a single wall as a machine that reads the tokens of a row one after the other (lean/WallStates.lean).

    python3 wall_states.py            about 5 seconds
    python3 wall_states.py lean       print lean/WallStates.lean's table

A state is what stands between the tokens that are settled and the part of the row that is not known yet: walls, and tokens that the head can not work off
without knowing more.  Reading a token means to put it behind the state and to make visits as long as the rest of the row does not matter.
1. The states for tokens 0 to n, n = 1 and 2.  For n = 3 there is no end in sight: more than 600,000 states, some with ten walls.
2. The most empty tokens in a row that are left while there is still a wall, and at the end when the wall is gone, over all rows of tokens 0 to n.
3. That the table in lean/WallStates.lean is the one for n = 2.
4. For n = 3: a row without three empty tokens in a row in which one wall N0 leaves nine.
"""
import os
import sys

from group_meetings import show
from groups import shown, split
from right_end import trip
from round_rule import HERE
from trip_rules import N0, U, token

CODES = {'N': 20, 'G': 30, 'J': 40, 'U': 50, 'H': 51}
EXAMPLE = (0, 2, 0, 1, 3, 0, 3, 0, 2, 3, 0, 0, 1, 0, 0, 1, 1, 1)


def read(state, token_read):
    """the visits, the tokens that are settled, and the new state; () when the wall is gone"""
    row, out, visits = state + (token_read,), [], 0
    while True:
        front, walls, behind = split(list(row))
        out += front
        if not walls:
            return visits, tuple(out + behind), ()
        row = tuple(walls + behind)
        got = shown(trip, row)
        if not got:
            return visits, tuple(out), row
        row, visits = got[0], visits + 1


def machine(most):
    states, moves = [(U,), (N0,)], {}
    for s in states:
        for x in range(most + 1):
            moves[s, x] = read(s, x)
            new = moves[s, x][2]
            if new and new not in states:
                states.append(new)
    return states, moves


def run_of(empty, tokens):
    """the empty tokens in a row at the end, if there were so many before, and the most on the way"""
    most = empty
    for x in tokens:
        empty = 0 if x else empty + 1
        most = max(most, empty)
    return empty, most


def bounds(states, moves, most):
    """for each state the most empty tokens in a row that can stand in front of it; the most on the way; the most when the wall is gone"""
    todo, way, gone = [(U,), (N0,)], 0, 0
    ends = {s: 0 for s in todo}
    while todo:
        s = todo.pop()
        for x in range(most + 1):
            _, out, new = moves[s, x]
            end, longest = run_of(ends[s], out)
            if new:
                way = max(way, longest)
                if end > ends.get(new, -1):
                    ends[new] = end
                    todo.append(new)
            else:
                way, gone = max(way, longest), max(gone, end)
    return ends, way, gone


def code(state):
    """tokens as they are; 40 is a wall and a 0, 52 the cells 0 1"""
    out = []
    for x in state:
        if token(x):
            out.append(x)
        elif x[0] != '?':
            out.append(CODES[x[0]] + x[1])
        elif x[1] == '0' and out[-1] == CODES['U']:
            out[-1] = CODES['J']
        else:
            assert x[1] == '01'
            out.append(52)
    return out


def table(states, moves, ends, most):
    number = {s: i for i, s in enumerate(states)}
    for s in states:
        row = [(visits, list(out), number.get(new, len(states))) for visits, out, new in (moves[s, x] for x in range(most + 1))]
        yield f'  ({code(s)}, {ends[s]}, [{", ".join(f"({v}, {o}, {n})" for v, o, n in row)}])'


def main():
    only_table = len(sys.argv) > 1
    for most in (1, 2):
        states, moves = machine(most)
        ends, way, gone = bounds(states, moves, most)
        if not only_table:
            print(f'tokens 0 to {most}: {len(states)} states; at most {way} empty tokens in a row left, at most {gone} at the end when the wall is gone')
    rows = ',\n'.join(table(states, moves, ends, 2))
    if only_table:
        print(rows)
        return
    with open(os.path.join(HERE, '..', 'lean', 'WallStates.lean')) as f:
        ok = rows in f.read()
    print('the table in lean/WallStates.lean:', 'the same' if ok else 'WRONG')
    state, left = (N0,), []
    for x in EXAMPLE:
        _, out, state = read(state, x)
        left += out
    print(f'N0 in front of {show(EXAMPLE)} leaves {show(left)} : {run_of(0, left)[1]} empty tokens in a row')
    sys.exit(not ok)


if __name__ == '__main__':
    sys.setrecursionlimit(20000)
    main()
