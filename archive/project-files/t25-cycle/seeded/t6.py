from lookback import *
from start import start_at
import sys
c = start_at(int(sys.argv[1]))
c = Config(key_of(c)[1], c.state, key_of(c)[2])
choice = sys.argv[3] if len(sys.argv)>3 else ''
ci=0
for it in range(int(sys.argv[2])):
    try:
        run(M, c, lambda cf: False, max_moves=200000, rotate=True)
    except TouchContext as ex:
        t = ex.args[0]
        side = 'r' if (c.right and canon(c.right)[0] == t) else 'l'
        r = discover(c.state, t.tmpl, side, list(c.left) if side=='r' else list(c.right))
        print('touch', side, STATES[c.state], tstr(canon(c.left)[-10:]), '|', tstr(canon(c.right)[:8]))
        if r:
            print('   rule', r[0], tstr(r[1]))
            n, tp = r
            if side=='r':
                c = Config(c.left[:len(c.left)-n] + [Region(name='R', tmpl=tp)] + c.left[len(c.left)-n:], c.state, canon(c.right)[1:])
            else:
                cl = canon(c.left); c = Config(cl[:-1], c.state, c.right[:n] + [Region(name='R', tmpl=tp)] + c.right[n:])
            continue
        lb = lb_discover_r(c.state, t.tmpl, c.left) if side=='r' else lb_discover_l(c.state, t.tmpl, c.right)
        if lb:
            n, tp, u, ep = lb
            print('   lookback rule ctx', n, 'Tp', tstr(tp), 'u', tstr(u))
            if side=='r':
                L=canon(c.left); c = Config(L[:len(L)-len(u)] + [Region(name='R', tmpl=tp)] + list(u), c.state, canon(c.right)[1:])
            else:
                R=canon(c.right); cl=canon(c.left); c = Config(cl[:-1], c.state, list(u) + [Region(name='R', tmpl=tp)] + R[len(u):])
            continue
        rr = try_rotations2(c, t, side)
        if rr:
            c = rr[0]; print('   rotate', tstr(rr[1][1]), rr[1][0]); continue
        if side=='r':
            cr=canon(c.right)[1:]; v=fresh(); c=Config(c.left, c.state, inst(t.tmpl,v)+[t]+cr)
        else:
            cl=canon(c.left); v=fresh(); c=Config(cl[:-1]+[t]+inst(t.tmpl,v), c.state, c.right)
        print('   unfold')
    except NeedSplit as ex:
        v = list(ex.args[0].n.c)[0]
        ch = choice[ci] if ci < len(choice) else '1'; ci+=1
        e = Lin(0) if ch=='0' else Lin(v)+1
        print('split', ex.args[0], '->', e)
        c = Config(subst(c.left, v, e), c.state, subst(c.right, v, e))
    except Halted:
        print('HALT', c); break
print(c)
