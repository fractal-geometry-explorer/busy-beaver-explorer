"""Check odojump.jump (both phases) against tick-by-tick macro moves at states met by the accelerated run.
usage: python3 testjump2.py MACHINE SECONDS NTESTS"""
import sys, os, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro as M, odojump as J, odorun as O
M.use_machine(sys.argv[1]); TL = float(sys.argv[2]); NT = int(sys.argv[3])
st, t = O.start(); R = O.Run(st, t); random.seed(7)
t0 = time.time(); tested = {'plain': 0, 'other': 0}; bad = 0
while time.time() - t0 < TL and sum(tested.values()) < NT:
    s = R.st
    if random.random() < 0.05:
        kind = 'plain' if J.parse(s) is not None else ('other' if s[1][0] == 1 and s[2][0] == '10' else None)
        a = [s[0], s[1][:], s[2][:], s[3]]
        r = J.jump(a, random.randint(8, 2000))
        if r is not None and kind:
            b = [s[0], s[1][:], s[2][:], s[3]]; tot = 0
            for k in range(r[0]):
                d, e = M.move(b); tot += d
            if (a[0], M.tostr(a[1], a[2], a[3]), r[1]) != (b[0], M.tostr(b[1], b[2], b[3]), tot):
                bad += 1; print('BAD', kind, r[0], s[0], s[1][:5], s[2][:5])
            tested[kind] += 1
    R.step()
print('tested', tested, 'bad', bad, 'moves reached %.3g' % R.moves)
