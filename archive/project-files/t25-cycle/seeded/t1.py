from absrun import *
fE = tuple(tokens('(001001)^k+1 0 0 0 1'))
R = Region(name='R', tmpl=fE)
c = Config([Ctx('X')], STATES.index('D'), tokens('0 1 0 0 1 1') + [R, Ctx('Y')])
try:
    run(M, c, lambda cf: False, max_moves=10000, rotate=True)
except TouchContext as ex:
    print('touch', ex.args[0], '\n  ', c)
    print(discover(c.state, R.tmpl, 'r', c.left))
