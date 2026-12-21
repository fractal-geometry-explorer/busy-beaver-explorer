import sys; sys.path.insert(0,'.')
import macro as M, odorun as O, odojump as J
M.use_machine('1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD')
st,t=O.start(); R=O.Run(st,t)
while not (R.moves>2*10**7 and R.st[1][0]==1 and J.jump(R.st[:1]+[R.st[1][:],R.st[2][:],R.st[3]]) is None): R.step()
for i in range(12):
    s=R.st; print(s[0], s[1][:5], s[2][:5], O.key(s)[2][:5])
    d,e=M.move(R.st); print('   steps',d,e)
