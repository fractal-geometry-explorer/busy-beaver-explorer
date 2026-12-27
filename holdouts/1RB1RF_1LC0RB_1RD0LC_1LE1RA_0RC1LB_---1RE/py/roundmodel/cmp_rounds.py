"""c/rounds.cpp against model.py and the machine: the same word after each of the first 700 rounds.

Run from py/roundmodel after making kw.txt (see the README) and ../../c/rounds:  python3 cmp_rounds.py
"""
import subprocess
from model import applyP, tok
ws = [l.split()[1] for l in open('kw.txt') if not l.startswith(('HALT', 'odd'))]
Z = tok(ws[0][4:])
lines = subprocess.run(['../../c/rounds', '700', '700', 'dump'], capture_output=True, text=True).stdout.split('\n')
for r in range(700):
    s = ''.join(applyP(Z)).rstrip('0')
    Z = tok(s)
    assert s == lines[r].rstrip('0'), r
    if r + 1 < len(ws):
        assert ws[r + 1][4:].rstrip('0') == s, r
print('same word after each of 700 rounds;', min(700, len(ws) - 1), 'of them compared with the machine')
