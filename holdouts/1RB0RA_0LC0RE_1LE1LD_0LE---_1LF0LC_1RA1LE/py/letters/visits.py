"""Every visit of the left end in state E (exact accelerated run of ../clock.py): `time block NEW|. word`, where NEW
marks the first visit of a phase.  usage: python3 visits.py LOG10STEPS > visits.txt"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import clock
m = '1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE'
h = clock.Hybrid(m); last = None
for t, L, W in h.visits(10 ** int(sys.argv[1])):
    if t == 'HALT':
        print('HALT'); break
    tag = '.' if last is not None and L == last + 2 else 'NEW'
    print(clock.sci(t), L, tag, ''.join(map(str, W)), flush=True)
    last = L
