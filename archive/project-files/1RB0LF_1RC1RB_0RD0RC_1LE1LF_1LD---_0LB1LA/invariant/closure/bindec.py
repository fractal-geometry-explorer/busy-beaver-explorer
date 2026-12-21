import itertools
def decode(w):
    """Leading binary numeral: 1-bits are 1^2, a gap of 4z+2 zeros = z zero bits between ones,
    the first gap of 4t+3 zeros ends it with t trailing zero bits. Returns (n, index of the next run) or None."""
    r=[(a,len(list(g))) for a,g in itertools.groupby(w)]
    if not r or r[0]!=(1,2): return None
    bits="1"; i=1
    while i<len(r):
        a,g=r[i]
        if a!=0: return None
        if g%4==2:
            if i+1>=len(r) or r[i+1]!=(1,2): return None
            bits+="0"*((g-2)//4)+"1"; i+=2
        elif g%4==3:
            bits+="0"*((g-3)//4); return int(bits,2), i+1, bits
        else: return None
    return None
