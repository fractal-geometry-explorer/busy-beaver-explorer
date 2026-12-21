"""Run-length engine of the R03 core tables in the frame of 37843 (1RB0LC_1RC0RA_1LA0LD_1LE0RB_?1LF_0LA---)."""
import sys, os
SRC = '/home/user/r03/job'
sys.path.insert(0, SRC)
import engine
MACH = {  # machine: (E0 in frame, start state in frame)
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---': ('1RB', 'A'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---': ('1LC', 'A'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---': ('1RD', 'A'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---': ('1RB', 'B'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---': ('1LC', 'B'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---': ('1RD', 'B'),
}
def setup(m):
    e0, st = MACH[m]
    engine.T[('E', 0)] = (1, 1 if e0[1] == 'R' else -1, e0[2])
    e = engine.Eng(); e.st = st
    return e
if __name__ == '__main__':
    m = sys.argv[1]; N = float(sys.argv[2]); every = len(sys.argv) > 3
    e = setup(m); n = 0; nxt = 10
    while e.steps < N:
        if not e.run_event(): print('HALT', e.steps); break
        n += 1
        if every or e.steps >= nxt:
            t = e.tokens(); print(e.steps, n, len(t), ' '.join(t[:60]), '...' if len(t) > 60 else '')
            while nxt <= e.steps: nxt *= 10
    print('end', e.steps, n)
