import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/py')
import drift_events as E
SP=E.SP
dg=[('S',0),('S0',2000),('S3',5),('S1',0),('S3',24),('S3',300)]
print('start',E.show(dg),'pairs (K,D):',E.pairs(dg))
s=(False,dg,1203,'E')
for i in range(20000):
    r=SP.sweep(s)
    if r[0]!='ok': print('sweep',i,r[0].upper(),E.show(s[1]),s[2]); break
    s=r[1]
    if E.std(s[1]) and i<400 and i%40==0: print(i,E.show(s[1]),E.pairs(s[1]))
