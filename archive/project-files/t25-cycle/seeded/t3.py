from start import *
import sys
c = start_at(int(sys.argv[1]))
c = Config(key_of(c)[1], c.state, key_of(c)[2])
for it in range(int(sys.argv[2])):
    try:
        run(M, c, lambda cf: False, max_moves=100000, rotate=True)
    except TouchContext as ex:
        t = ex.args[0]
        side = 'r' if (c.right and canon(c.right)[0] == t) else 'l'
        r = discover(c.state, t.tmpl, side, list(c.left) if side=='r' else list(c.right))
        print('touch', side, STATES[c.state], tstr(canon(c.left)[-14:]), '|', tstr(canon(c.right)[:8]), '\n   rule', r)
        if not r:
            if side=='r':
                cr=canon(c.right)[1:]; v=fresh(); c=Config(c.left, c.state, inst(t.tmpl,v)+[t]+cr)
            else:
                cl=canon(c.left); v=fresh(); c=Config(cl[:-1]+[t]+inst(t.tmpl,v), c.state, c.right)
            print('   unfold'); continue
        n, tp = r
        if side=='r':
            c = Config(c.left[:len(c.left)-n] + [Region(name='R', tmpl=tp)] + c.left[len(c.left)-n:], c.state, canon(c.right)[1:])
        else:
            cl = canon(c.left); c = Config(cl[:-1], c.state, c.right[:n] + [Region(name='R', tmpl=tp)] + c.right[n:])
    except NeedSplit as ex:
        v = list(ex.args[0].n.c)[0]
        c = Config(subst(c.left, v, Lin(v)+1), c.state, subst(c.right, v, Lin(v)+1))
    except Halted:
        print('HALT', c); break
