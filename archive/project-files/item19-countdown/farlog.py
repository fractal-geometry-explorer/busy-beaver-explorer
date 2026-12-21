"""Log every top-level right-end arrival of the lockstep product's region-memo run (exact): log10(steps), decoded
list. Usage: python3 farlog.py SECONDS OUT"""
import sys, time, threading, math
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py')
import ratrack as R
RA = R.RA
P = '1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE'
sec = float(sys.argv[1]); out = open(sys.argv[2], 'w')
def lg(x):
    d = RA.ndigits(x)
    if d < 300: return math.log10(x)
    return d - 1 + math.log10(int(str(x)[:15]) / 1e14)
def go():
    s = RA.Sim(P, 6); t0 = time.time(); s.deadline = t0 + sec
    sys.setrecursionlimit(1000000); last = None
    try:
        while time.time() < s.deadline:
            if len(s.R) == 1 and s.d == 1:
                s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
                dec = R.decode(s.L[1:], 6)
                tail = ' '.join(dec.split()[-12:])
                if tail != last:
                    out.write('%.6f %s | %s\n' % (lg(s.steps), tail, dec if len(dec) < 400 else '...')); out.flush()
                    last = tail
                continue
            s.q = s.E(s.L, s.R, 1, s.q, s.d, None); s.d = 1
    except Exception as e:
        out.write('EXC %r\n' % e)
    out.write('END %.3f halted %s\n' % (lg(s.steps), s.halted)); out.flush()
threading.stack_size(1024*1024*1024); th = threading.Thread(target=go); th.start(); th.join()
