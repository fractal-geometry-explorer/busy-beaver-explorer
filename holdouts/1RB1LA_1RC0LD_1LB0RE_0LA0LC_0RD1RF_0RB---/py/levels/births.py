"""Census of births in 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- (README, "Where fuel runs out").

A birth is the round in which the reservoir is empty and the last active D turns into a new marker `0 t^2` at the
right end; the old wall freezes where it stands.  For each birth this prints the old wall: for a plain drifting
marker `D t^a m t^b` the run it was eating had Y = a + (b - 18)/5 + 8 cells when it was entered, so a/Y is the
remainder left uneaten; any other wall (generator phase, passage, fast marker, merge) is printed as its last tokens.

Runs the lifted simulator lsim3.py (exact to 4.2e16 steps, trusted cycle and block jumps beyond; see
/mnt/project-files/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/levels/NOTES.md) from blank tape for WALLSECONDS.

usage: python3 births.py WALLSECONDS LSIM3_DIR > ../../data/births_census.txt
"""
import sys
sys.path.insert(0, sys.argv[2])
import lsim3


def tokens(e, G):
    t = []
    for x in G:
        if x[0] == 'U':
            t = [('U', x[1], x[2])]
            continue
        w, c = x
        if w == '110':
            t.append(c)
        elif w in ('0', '1'):
            t += [w] * c
        else:
            t.append(('?', w, c))
    return t + e[:-3]


def main():
    X = lsim3.LSim(); X.start()
    prev = [False]; out = []

    def log(X):
        e = X.end
        b = e is not None and len(e) >= 2 and e[-2] == '0' and e[-1] == 2
        if b and not prev[0]:
            out.append((X.rnd, list(e), [list(x) for x in X.G[-10:]]))
        prev[0] = b
    X.run(1e300, wall=float(sys.argv[1]), log=log)
    print('# rounds %.3e, steps %.3e, births %d' % (X.rnd, X.steps, len(out)))
    for r, e, G in out:
        t = tokens(e, G)
        if len(t) >= 5 and isinstance(t[-1], int) and isinstance(t[-3], int) and t[-2] in ('0', '1') \
                and t[-4] == '0' and t[-5] == '1':
            a, m, b = t[-3], t[-2], t[-1]
            Y = a + (b - 18) / 5 + 8
            print('%.3e drift Y=%.4e a=%d b=%d m=%s a/Y=%.4f' % (r, Y, a, b, m, a / Y))
        else:
            s = ' '.join(str(x) if not isinstance(x, int) else ('t^%d' % x if x < 10 ** 6 else 't^%.2e' % x)
                         for x in t[-9:])
            print('%.3e other %s' % (r, s))


if __name__ == '__main__':
    main()
