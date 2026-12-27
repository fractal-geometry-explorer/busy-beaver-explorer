"""The left end of 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD works by itself.

usage: python3 left.py           the two rounds of the left end, for every word on its right
       python3 left.py check N   N random words: c/rounds.cpp (path in the environment variable ROUNDS) against plain steps
       python3 left.py run       the machine from blank tape to step 10,257,532: every round there against c/rounds.cpp

The tape at the start of a round is LEFT[k] w, head on cell 8 in state E.  Whatever w is, as long as an entry into w in
state D comes back in state A and one in state B comes back in state D, the tape becomes LEFT[1-k] 011011 w', where w' is w
after the entries ENTRIES[k]."""
import os
import random
import subprocess
import sys

MACHINE = '1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD'
T = {(s, b): None if p[3 * b] == '-' else (int(p[3 * b]), 1 if p[3 * b + 1] == 'R' else -1, p[3 * b + 2])
     for s, p in zip('ABCDEF', MACHINE.split('_')) for b in (0, 1)}
LEFT = ['1001110011101101101101101101101101100111011011011011011011011100000111011',
        '1001110011101101101101101101101101100111011011011011011011000000000110011']
ENTRIES = ['D' + 'B' * 7, 'DB' * 4 + 'B' * 8]
TOKEN = {'G': '011011', 'a': '0111', 'b': '0000', 'c': '0110'}


def left_round(k):
    """run the left end alone until it reads LEFT[1-k] with the head on cell 8 in state E; entries to the right, steps, rest"""
    t, x, s = [int(c) for c in LEFT[k]], 8, 'E'
    seq, steps = '', 0
    while steps < 10 ** 5:
        t[x], d, s = T[s, t[x]]
        x += d
        steps += 1
        if x < 0:
            t.insert(0, 0)
            x = 0
        elif x == len(t):
            seq += s
            s = {'D': 'A', 'B': 'D'}[s]
            x -= 1
        if x == 8 and s == 'E' and ''.join(map(str, t)).startswith(LEFT[1 - k]):
            return seq, steps, ''.join(map(str, t))[len(LEFT[0]):]


def plain(cells, entries):
    """the word after these entries by plain steps, or HALT"""
    t = [int(c) for c in cells] + [0] * 400
    for s in entries:
        x = 0
        while x >= 0:
            if T[s, t[x]] is None:
                return 'HALT'
            t[x], d, s = T[s, t[x]]
            x += d
    return ''.join(map(str, t)).rstrip('0')


def check(n):
    random.seed(1)
    asked, want = [], []
    for _ in range(n):
        k = random.randint(0, 1)
        w = 'G' * random.randint(2, 4) + ''.join(random.choice('Gabc') for _ in range(random.randint(1, 9)))
        cells = ''.join(TOKEN[c] for c in w)
        asked.append(f'{k} {cells}')
        want.append(plain(cells, ENTRIES[k]))
    got = ask(asked)
    print(sum(a == b for a, b in zip(got, want)), 'of', n, 'agree;', want.count('HALT'), 'of them halt')


def ask(lines):
    return subprocess.run([os.environ.get('ROUNDS', './rounds'), 'test'], input='\n'.join(lines) + '\n',
                          capture_output=True, text=True).stdout.split('\n')


def run():
    t, x, s, words = [0] * 1200, 500, 'A', []
    for n in range(1, 10257533):
        t[x], d, s = T[s, t[x]]
        x += d
        if s == 'E' and n >= 2064048 and d < 0 and x < 420 and t[x + 1] and not any(t[:x - 8]):
            tape = ''.join(map(str, t[x - 8:])).rstrip('0')
            for k in (0, 1):
                if tape.startswith(LEFT[k]):
                    words.append((n, k, tape[73:]))
    for (n, k, w), (n2, k2, w2) in zip(words, words[1:]):
        print('step', n, 'to', n2, 'agrees' if ask([f'{k} {w}'])[0] == w2[6:] and w2[:6] == '011011' and k2 == 1 - k else 'DIFFERS')


if __name__ == '__main__':
    if sys.argv[1:2] == ['check']:
        check(int(sys.argv[2]))
    if sys.argv[1:2] == ['run']:
        run()
    for k in (0, 1):
        seq, steps, rest = left_round(k)
        assert seq == ENTRIES[k] and rest == '011011'
        print('left end', k, 'enters', seq, 'in', steps, 'own steps, then left end', 1 - k, 'with', rest, 'added in front of the word')
