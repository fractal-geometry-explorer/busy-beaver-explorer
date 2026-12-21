from start import *
c = start_at(341253)
c2 = Config(*key_of(c)[1:2], c.state, key_of(c)[2])
c = Config(key_of(c)[1], c.state, key_of(c)[2])
for it in range(6):
    try:
        run(M, c, lambda cf: False, max_moves=100000, rotate=True)
    except TouchContext as ex:
        t = ex.args[0]
        side = 'r' if (c.right and canon(c.right)[0] == t) else 'l'
        print('touch', side, STATES[c.state], tstr(canon(c.left)[-12:]), '|', tstr(canon(c.right)[:6]))
        r = discover(c.state, t.tmpl, side, list(c.left) if side=='r' else list(c.right))
        print('  rule', r)
        if not r: 
            for kk,vv in list(RULES.items())[-3:]: print('   ',kk[0],kk[2],kk[3],vv)
            break
        n, tp = r
        if side=='r':
            c = Config(c.left[:len(c.left)-n] + [Region(name='R', tmpl=tp)] + c.left[len(c.left)-n:], c.state, canon(c.right)[1:])
        else:
            cl = canon(c.left); c = Config(cl[:-1], c.state, c.right[:n] + [Region(name='R', tmpl=tp)] + c.right[n:])
    except NeedSplit as ex:
        print('split', ex.args[0], '\n   ', tstr(canon(c.left)[-12:]), STATES[c.state], '>', tstr(canon(c.right)[:10])); break
