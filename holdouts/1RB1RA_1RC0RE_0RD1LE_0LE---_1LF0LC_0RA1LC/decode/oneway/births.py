#!/usr/bin/env python3
"""Check the birth rules of ../STACK.md ("From birth to birth") on the output of `./jump births T N`.

    ./jump births 30000000 60 > births.txt
    python3 births.py births.txt

A birth is a trip that starts with c = 5. The word is then `5 (13)^r s1 (13)^a1 s2 ...` with separators s: `14` is a wall, `11` a front.
"""
import re, sys


def parse(word):
    """[(run length, separator after it), ...]"""
    runs = []
    for x in re.findall(r'\[\d+\]|[^\[\]]+', word):
        if x[0] == '[':
            runs.append([int(x[1:-1]), ''])
        elif runs:
            runs[-1][1] = x
    return runs


def time_to_next(runs):
    r, s = runs[0]
    if s == '14': return 4 * r + 5
    if s == '11' and runs[1][1] == '14': return 4 * r + 8 * runs[1][0] + 13
    if s == '1114': return 4 * r + 13          # the same with no copy between front and wall
    return None


def main(path):
    births = {}
    for line in open(path):
        p = line.split()
        if len(p) == 3 and p[0] == 'B': births[int(p[1])] = parse(p[2])
    births = sorted(births.items())
    n = {'time': [0, 0], 'crossed': [0, 0], 'stopped inside': [0, 0]}; other = 0
    for (t, old), (t2, new) in zip(births, births[1:]):
        want = time_to_next(old); good = want == t2 - t
        n['time'][good] += 1
        if not good: print('time to the next birth: trip', t, 'runs', old[:3], 'time', t2 - t)
        if old[0][1] != '14' or t < 300: continue
        left = old[0][0]                                  # the front travels as many copies as the first run had
        for j in range(1, min(len(old) - 1, len(new) - 1)):
            a, s = old[j]; even = old[j - 1][0] % 2 == 0  # only the run before decides about the odd copy
            if s != '14': other += 1; break
            if a + 1 + even <= left:                      # the front crosses this run and its wall
                good = new[j - 1] == [2 * a + 1 + even, '14']
                n['crossed'][good] += 1; left -= a + 1 + even
                if not good: print('crossed: trip', t, 'run', j, old[:j + 2], '->', new[:j + 1], 'left', left); break
            else:                                         # it stops inside
                good = new[j - 1] == [2 * left + (not even), '11'] and new[j] == [a - left - 1 + even, '14']
                n['stopped inside'][good] += 1
                if not good: print('stopped inside: trip', t, 'run', j, old[j - 1:j + 2], 'left', left, '->', new[j - 1:j + 2])
                break
    print(len(births), 'births, last in trip', births[-1][0])
    for k, (bad, ok) in n.items(): print(f'  {k}: right {ok} times, wrong {bad} times')
    print(f'  not covered (another front or separator inside the list): {other} births')


if __name__ == '__main__':
    main(sys.argv[1])
