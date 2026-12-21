LET=[('t','1010'),('E0','010001010'),('E1','110001010'),('E2','010011010'),('E3','110011010'),('a0','01001010'),('a1','11001010'),('d0','01010'),('d1','11010'),('q','010'),('p','10')]
ENDS={'1':'x3','0101':'x4','1101':'x5','11':'o1','01001':'o2','11001':'o3','100101':'u0'}
def tok(s):
    out=[];i=0
    while i<len(s):
        rest=s[i:]
        if rest in ENDS: out.append(ENDS[rest]); return out
        for k,w in LET:
            if rest.startswith(w): out.append(k); i+=len(w); break
        else:
            out.append('?'+rest); return out
    return out
