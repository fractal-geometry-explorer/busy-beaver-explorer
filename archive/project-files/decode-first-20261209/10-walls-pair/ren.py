import sys
def ren(tm, perm):  # perm: dict old->new letter
    rows=tm.split('_'); out=[None]*6
    for i,r in enumerate(rows):
        o=chr(65+i); t=[]
        for k in (0,3):
            c=r[k:k+3]
            t.append(c if c=='---' else c[:2]+perm[c[2]])
        out[ord(perm[o])-65]=''.join(t)
    return '_'.join(out)
M ="1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC"
M1="1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD"
M2="1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF"
p1=dict(A='A',B='B',C='D',D='C',E='E',F='F')
p2={chr(65+i):chr(65+(i-1)%6) for i in range(6)}
print("M  ",M); print("M1'",ren(M1,p1)); print("M2'",ren(M2,p2), "start", p2['A'])
