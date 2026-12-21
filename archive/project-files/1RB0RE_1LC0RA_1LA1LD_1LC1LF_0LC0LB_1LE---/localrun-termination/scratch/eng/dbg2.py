from engine import *
c=Config.parse('Lw (01)^4 1 0 1 0 0 E> (1)^c+1 Y')
print(c, c.left)
for i in range(6):
    r=safe_step(c); print(r[0], c, [str(x) for x in r[1:]])
    if r[0]!='ok': break
