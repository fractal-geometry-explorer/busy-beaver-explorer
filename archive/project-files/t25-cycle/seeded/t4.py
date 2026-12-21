from absrun import *
RF = tuple(tokens('0 0 0 1 (001001)^k+1'))
u = tokens('1 0 1 1 0 1 1 0 1 1 0 1 1 0')
for n in range(0,8):
    uu = u[len(u)-n:] if n else []
    X,Y=Ctx('X'),Ctx('Y')
    c = Config([X]+uu, STATES.index('E'), inst(RF,'k')+[Y])
    try:
        run(M,c,lambda cf: False, max_moves=5000, rotate=True)
    except Exception as ex:
        print(n, type(ex).__name__, ex.args[0], '|', tstr(canon(c.left)), STATES[c.state],'>', tstr(canon(c.right)))
