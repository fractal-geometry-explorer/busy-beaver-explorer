def parse(s):
    T={}
    for i,blk in enumerate(s.split('_')):
        q="ABCDEF"[i]
        for c in (0,1):
            t=blk[3*c:3*c+3]
            T[(q,c)] = None if t[0]=='-' else (int(t[0]),t[1],t[2])
    return T
ORIG=parse("1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF")
