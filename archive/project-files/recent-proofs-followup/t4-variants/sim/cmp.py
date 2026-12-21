import sys; sys.path.insert(0,'/tmp/t4v/s')
import tr, rules
from tr import mk, run
T3=mk("1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---")
for nm,t in [('V3',"1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB1LE_0RA---"),('V4',"1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB1RF_0RA---"),('T4',"1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---")]:
    V=mk(t); broken={}
    for name,par,c in rules.rules:
        import copy
        a=run(T3,(list(c[0]),c[1],c[2])); b=run(V,(list(c[0]),c[1],c[2]))
        if a[0]!=b[0] or a[2]!=b[2]: broken.setdefault(name,[]).append((par,a[2],b[2]))
    print(nm,'broken:',sorted(broken))
    if nm!='T4':
        for k,v in sorted(broken.items()): print('  ',k,v[0])
