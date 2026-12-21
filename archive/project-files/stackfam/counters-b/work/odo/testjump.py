import sys, random; sys.path.insert(0,'/tmp/w/odo')
import macro as M, odojump as J
if len(sys.argv)>1 and '_' in sys.argv[1]: M.use_machine(sys.argv[1])
t, n, w = M.START
st = M.state(n, w)
random.seed(3)
moves=0; tested=0; bad=0
while moves < int(sys.argv[2] if len(sys.argv)>2 else 300000):
    # occasionally test a jump against plain ticks
    p = J.parse(st)
    if p is not None and random.random() < 0.02:
        X, D, bK = p
        Nm = J.maxjump(X, D)
        if Nm >= 8:
            N = random.randint(8, min(Nm, 3000))
            a = [st[0], st[1][:], st[2][:], st[3]]
            r = J.jump(a, N)
            if r is not None:
                b = [st[0], st[1][:], st[2][:], st[3]]; tot = 0
                for k in range(N):
                    d, e = M.move(b); tot += d
                ok = (a[0] == b[0] and M.tostr(a[1], a[2], a[3]) == M.tostr(b[1], b[2], b[3]) and tot == r[1])
                tested += 1
                if not ok:
                    bad += 1
                    if bad < 4: print('BAD', N, st[0], st[1][:6], st[2][:6], 'jump', a[0], a[1][:6], a[2][:6], r[1], 'ticks', b[0], b[1][:6], b[2][:6], tot)
    d, e = M.move(st); moves += 1
    if isinstance(d, tuple): print('halt?', d); break
print('moves', moves, 'jumps tested', tested, 'bad', bad, 'state n', st[0], 'K', len(st[1]))
