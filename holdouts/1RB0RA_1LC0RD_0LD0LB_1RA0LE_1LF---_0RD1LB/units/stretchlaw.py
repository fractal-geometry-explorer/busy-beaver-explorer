"""Checks the gap rule of a stretch: asleep (a b)n, then a word of 5 letters and the steady rhythm 0222: awake with a-4 b+12 or a+12 b-4;
then a word of 5 letters: asleep again with 8 more in each gap.   usage: python3 stretchlaw.py ./feedrow"""
import re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
def run(x):
    out = subprocess.run([sys.argv[1], 'words', *x], capture_output=True, text=True).stdout
    assert 'halts 0, given up 0' in out, out
    return [(tuple(sorted(int(re.match(r'\d+', w)[0]) for w in m[1].split())) * (2 if ' ' not in m[1] else 1), {w[-2:] for w in m[1].split()}, m[2], int(m[3])) for m in re.finditer(r'\n  (\S+(?: \S+)?) \| units (as before|fewer|more).*?to (\d+)', out)]
def check(p):
    a, b = p; bad = []; front = 0
    for g, u, n, f in run(['0u0 (%du0 %du0)20' % (a, b), '', '5', '(0222)110']):
        front = max(front, f)
        if u != {'v6'} or n != 'as before' or g not in (tuple(sorted((a - 4, b + 12))), tuple(sorted((a + 12, b - 4)))): bad.append(('wake', p, g, u, n))
    x, y = a - 4, b + 12
    for g, u, n, f in run(['0v6 (%dv6 %dv6)20' % (x, y), '(0222)5', '5']):
        front = max(front, f)
        if u != {'u0'} or n != 'as before' or g != tuple(sorted((x + 8, y + 8))): bad.append(('sleep', p, g, u, n))
    return bad, front
if __name__ == '__main__':
    todo = [(a, b) for a in range(26, 91, 4) for b in range(26, 91, 4)]
    with ThreadPoolExecutor(4) as pool: r = list(pool.map(check, todo))
    print('pairs of gaps', len(todo), ', exceptions', sum(bool(x[0]) for x in r), ', most units in front', max(x[1] for x in r)); print(*[x[0] for x in r if x[0]][:5], sep='\n')
