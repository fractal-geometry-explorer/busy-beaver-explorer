#!/usr/bin/env python3
"""The three base-3 sweep counters as one map on words, and the condition each round should pass on.

  python3 wordmap.py rules N        N random words: the map against the machine, round by round, halts included
  python3 wordmap.py zeros N        N random all-zero lists, v = 0..39: the result needs at most v credit
  python3 wordmap.py orbit R        the runs from blank tape in states A, B and D: R rounds each, condition checked
  python3 wordmap.py gap            an all-zero list whose second round leaves the condition
  python3 wordmap.py loose N        both conditions at 11 rounds from N random all-zero lists
  python3 wordmap.py cut N          the same starts with pairs 01 taken away: do they still run?

visit(x) is the word left behind when the head enters x from the left and comes back (lean/RoundRules.lean, `Ev`);
None means that it halts.  A round takes the word x to visit('1' + x).
"""
import random
import re
import sys

TABLE = {'A': ('1RB', '1RF'), 'B': ('1RC', '0RA'), 'C': ('1LD', '1RE'),
         'D': ('1LE', '0LE'), 'E': ('0RA', '0LD'), 'F': ('0RB', None)}
SHORT = {'01': 's', '0001': 'a', '0011': 'b', '0010': 'c', '0000': 'z'}
sys.setrecursionlimit(100000)


def visit(x):
    done = ''
    while True:
        y = x + '00000'
        if y[:3] == '000':
            return (done + '001' + x[3:]).rstrip('0')
        if y[:4] == '0011':
            return (done + '0010' + x[4:]).rstrip('0')
        if y[:2] == '01':
            done, x = done + '01', x[2:]
        elif y[:4] == '0010':
            done, x = done + '0001', x[4:]
        elif y[:4] == '1000':
            done, x = done + '0101', x[4:]
        elif y[:5] == '10011':
            return (done + '01000' + x[5:]).rstrip('0')
        elif y[:3] == '101' or y[:5] == '10010':
            head, rest = ('1', x[3:]) if y[2] == '1' else ('001', x[5:])
            inner = visit(rest)
            if inner is None:
                return None
            done, x = done + '01', head + inner
        else:
            return None


def show(x):
    """s = 01, digits a b c = 0001 0011 0010, z = 0000, ! = a 1 in between"""
    x, out = x.rstrip('0'), ''
    while x:
        if x[0] == '1':
            out, x = out + '!', x[1:]
        elif x[:2] == '01':
            out, x = out + 's', x[2:]
        else:
            out, x = out + SHORT[(x + '000')[:4]], x[4:]
    return out


def enough(g, x):
    """The condition: with g hits to come, every digit of x is turned to 0 before the hits run out."""
    x = x.rstrip('0')
    while x:
        if x[:2] == '01':
            g, x = g + 1, x[2:]
        elif x[:4] == '0001':
            g, x = g // 3, x[4:]
        elif x == '001':
            return True
        else:
            hits = 2 if (x + '000')[:4] in ('0000', '0011') else 1
            if g < hits:
                return False
            for _ in range(hits):
                x = visit(x)
                if x is None:
                    return False
            g -= hits
    return True


def number(x):
    """The base-3 number the digits show if x has digits and pairs only (top digit 001 counts 0), else None."""
    total, unit = 0, 1
    x = x.rstrip('0')
    while x and x != '001':
        if x[:2] == '01':
            x = x[2:]
            continue
        digit = {'0001': 0, '0011': 1, '0010': 2}.get((x + '000')[:4])
        if digit is None:
            return None
        total, unit, x = total + digit * unit, unit * 3, x[4:]
    return total


def loose(g, x):
    """The looser condition: digits may stay if the hits cover the number they show, and a mark may stay unfinished
    if the number behind it is at most 4."""
    x, before = x.rstrip('0'), g
    while x:
        shown = number(x)
        if shown is not None and shown <= before:
            return True
        if x[:2] == '01':
            g, x = g + 1, x[2:]
        elif x[:4] == '0001':
            g, x = g // 3, x[4:]
            before = g
        elif x == '001':
            return True
        else:
            hits = 2 if (x + '000')[:4] in ('0000', '0011') else 1
            if g < hits:
                behind = number(x[1 if x[0] == '1' else 4:].lstrip('1'))
                return behind is not None and behind <= 4
            for _ in range(hits):
                x = visit(x)
                if x is None:
                    return False
            g, before = g - hits, max(before - hits, 0)
    return True


def machine(x, rounds):
    """Words at the next round starts, from the machine itself; 'HALT' if it halts."""
    left, right, state, ones, out = [], list(reversed('1' + x)), 'A', 0, []
    cell = right.pop()
    for _ in range(300000):
        if state == 'D' and cell == '0' and ones == 0:
            out.append(''.join(reversed(right)).rstrip('0'))
            if len(out) == rounds:
                break
        act = TABLE[state][int(cell)]
        if act is None:
            return out + ['HALT']
        state = act[2]
        if act[1] == 'R':
            left.append(act[0])
            ones += act[0] == '1'
            cell = right.pop() if right else '0'
        else:
            right.append(act[0])
            cell = left.pop() if left else '0'
            ones -= cell == '1'
    return out


def zero_list(rnd):
    x = ''.join('01' * rnd.choice((0, 0, rnd.randrange(5))) + '0001' for _ in range(rnd.randrange(1, 8)))
    return x + rnd.choice(('', '001'))


def main():
    what = sys.argv[1]
    num = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    rnd = random.Random(1)
    if what == 'rules':
        rounds = halts = 0
        for _ in range(num):
            x = ''.join(rnd.choice('01') for _ in range(rnd.randrange(18))).rstrip('0')
            real, mine, y = machine(x, 5), [], x
            while len(mine) < len(real):
                y = visit('1' + y)
                mine.append('HALT' if y is None else y)
                if y is None:
                    break
            assert mine == real, x
            rounds, halts = rounds + len(real), halts + (real[-1:] == ['HALT'])
        print(f'{num} words, {rounds} rounds, {halts} halts: no difference')
    elif what == 'zeros':
        for _ in range(num):
            x = first = zero_list(rnd)
            for v in range(40):
                y = visit('1' + x)
                assert y is not None and enough(v, y), (first, v)
                x = visit(x)
        print(f'{num} all-zero lists, 40 values each: v credit is always enough')
    elif what == 'orbit':
        for state, x in (('A', '001'), ('B', '01001'), ('D', '')):
            for r in range(num):
                assert enough(0, x), (state, r)
                x = visit('1' + x)
            print(f'state {state}: {num} rounds, condition true at every start, word now {len(x)} cells')
    elif what == 'loose':
        rounds = strict = looser = 0
        for _ in range(num):
            x = '01' * rnd.randrange(40) + zero_list(rnd)
            for _ in range(11):
                x = visit('1' + x)
                rounds, strict, looser = rounds + 1, strict + (not enough(0, x)), looser + (not loose(0, x))
        print(f'{rounds} round starts: condition fails at {strict}, looser condition at {looser}, no halt')
    elif what == 'cut':
        starts, bad = 0, {'0 to 2 pairs from every run': 0}
        bad.update({f'first run cut to 1/{f}': 0 for f in range(2, 7)})
        for _ in range(num):
            x = '01' * rnd.randrange(40) + zero_list(rnd)
            for _ in range(5):
                x = visit('1' + x)
                starts += 1
                tokens = show(x)
                runs = re.split('(s+)', tokens)
                short = ''.join('s' * max(0, len(r) - rnd.randrange(3)) if r[:1] == 's' else r for r in runs)
                first = len(tokens) - len(tokens.lstrip('s'))
                words = [short] + ['s' * -(-first // f) + tokens[first:] for f in range(2, 7)]
                for key, word in zip(bad, words):
                    y = ''.join({'!': '1', **{v: k for k, v in SHORT.items()}}[t] for t in word)
                    for _ in range(4):
                        y = visit('1' + y)
                        if y is None:
                            bad[key] += 1
                            break
        print(f'{starts} round starts; halts within 4 rounds:', bad)
    elif what == 'gap':
        x = '01' * 25 + '000100010001010101' + '0001010001' + '0001' * 3 + '01' * 6 + '0001'
        for r in range(6):
            print(r, 'holds' if enough(0, x) else 'FAILS', show(x))
            x = visit('1' + x)


if __name__ == '__main__':
    main()
