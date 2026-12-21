import sys; sys.argv=['x']; exec(open('screen49.py').read().split('machines=')[0])
for M,mir,qi,qo in [('1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---',True,'A','B'),('1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---',False,'C','A'),('1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA',False,'D','B'),('1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA',True,'E','B')]:
    T=parse(M,mir); f=lambda w,k=1: runk(T,qi,qo,[0,1],[1,0],W(w),k)
    out=[f('1'),f('0101'),f('1101'),f('10101'),f('010101')]
    print(M,[''.join(map(str,o)) if o else None for o in out])
