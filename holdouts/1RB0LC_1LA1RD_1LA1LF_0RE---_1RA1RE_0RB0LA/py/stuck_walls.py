"""stuck_walls.py : what makes the walls of ladder_births.py get stuck?

    python3 stuck_walls.py                  about 1 minute: 5,000,000 tokens of the run of state A
    python3 stuck_walls.py B 58500000       the run of state B and so many tokens: about 16 minutes

1. A long token is (01)^(3w+3) 0, one pair more than the token w (lean/LongToken.lean, next_long).  Stuck walls are one that is alone.
   Does a visit turn long z, w into z+1, long w, for small tokens?
2. One wall in front of ROW and then a token z, for z = 0 to 30: after which visits is only long z left, and what has it given?
   The machine is run on this row and nothing else, so it is the same whatever follows.
3. The run: how often is only a long token left of a group when the next group comes, how many tokens after it was that one sent, what was it just before,
   and how often did it take the way of ROW?
"""
import subprocess
import sys
import tempfile
from collections import Counter

from ladder_births import MOVE, NEXT, WRITE, cells
from token_run import build

WALL, ROW = '010110', [1, 3, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0]
FORMS = 5
TWICE = '01011011010'


def visit(word):
    """one visit to cells with an unknown rest behind: what is there then, and how often the head went on to the rest, or None if more cells are needed"""
    tape, p, state, end, through = [0, 1, 1] + [int(x) for x in word], 3, 0, len(word) + 3, 0
    while p >= 0:
        edge = end - 3 if through else end
        if not state and p == edge and tape[p - 3:p] == [0, 1, 1] and (not through or tape[p:p + 3] == [0, 1, 0]):
            end, p, through = p - 3, p - 4, through + 1      # the rest gets a visit too, and the head comes back
            continue
        if p >= end:
            return None
        x = tape[p]
        assert state != 3 or not x, 'halt'
        tape[p] = WRITE[state][x]
        p += MOVE[state][x]
        state = NEXT[state][x]
    if state or through and tape[end - 3:end] != [0, 1, 0]:
        return None
    return '010' + ''.join(map(str, tape[:end - 3 if through else end])), through


def split(word):
    """the tokens at the left end, and what follows"""
    out = []
    while True:
        k = 0
        while word.startswith('01', 2 * k):
            k += 1
        if k % 3 != 2 or not word.startswith('0010', 2 * k):
            return out, word
        out.append(k // 3)
        word = word[2 * k + 1:]


def long(w):
    return '01' * (3 * w + 3) + '0'


def follow(z):
    """tokens given at each visit until long z is left of WALL ROW z"""
    word, row, given = WALL, ROW + [z], []
    while word != long(z) or row:
        after = visit(word)
        if after is None:
            word += cells([row.pop(0)])
            continue
        out, word = split(after[0])
        given.append(tuple(out))
    return given


def main():
    state, tokens = (sys.argv[1], sys.argv[2]) if len(sys.argv) > 2 else ('A', '5000000')
    for z in range(20):
        for w in range(20):
            assert split(visit(long(z) + cells([w]))[0]) == ([z + 1], long(w)) and visit(long(z) + cells([w]))[1] == 0
    print('long z, w becomes z+1, long w in one visit that does not go further: z and w up to 19')
    ways = {tuple(follow(z)) for z in range(31)}
    print('a wall in front of', *ROW, 'z gives', *(' | '.join(' '.join(map(str, out)) for out in way) for way in ways), 'and long z, for z up to 30')
    with tempfile.TemporaryDirectory() as folder:
        lines = subprocess.run([build('token_run', folder), state, tokens, 'long'], capture_output=True, text=True, check=True).stdout.splitlines()
    print(f'run of state {state}: {lines[-1]}')
    found = [line.split() for line in lines[:-1]]
    print(len(found), 'groups are only a long token when the next one comes; tokens between the two:',
          dict(sorted(Counter(int(behind) - int(sent) for sent, behind, *_ in found).items())))
    print('just before:', dict(Counter('010 110 110 10 (10)^3w' if t[2].startswith(TWICE) and not (len(t[2]) - len(TWICE)) % 6 else t[2] for t in found)))
    word, row, forms = WALL, ROW + [0], []
    while word != long(0):
        after = visit(word)
        if after is None:
            word += cells([row.pop(0)])
            continue
        word = split(after[0])[1]
        forms.insert(0, word)
    print('on the way of the row above:', sum(t[2:] == forms[1:1 + FORMS] for t in found))
    print('the longest waits (sent, next group sent):', [tuple(map(int, t[:2])) for t in sorted(found, key=lambda t: int(t[0]) - int(t[1]))[:3]])


if __name__ == '__main__':
    main()
