exec(open('model.py').read())
for x in [(2,2),(3,4),(4,3),(4,2)]:
    for p in ['TL',(3,2),(2,2)]:
        print('dec',p,x,dec_rule(p,x))
Zl1=(0,1,1,1,1,1,1,1); Zl3=(0,0,1,1,1,1,1,1,1)
for e in [(3,2),(2,2),(3,3),(2,3),(4,3)]:
    print('exit Zl1',e,exit_rule(e,Zl1)); print('exit Zl3',e,exit_rule(e,Zl3))
for d0 in [(2,2),(3,3),(2,3),(3,4),(3,2)]:
    print('low 00',d0,low_rule(d0,(0,0)))
    print('low odd',d0,low_rule(d0,(0,1,1,1,1,1,1,0,0,0,0)))
    print('low 1^6',d0,low_rule(d0,(1,1,1,1,1,1)))
