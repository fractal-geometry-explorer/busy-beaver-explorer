import re
TOK=r"00(?:10)+"
def parseR(R):
    # R = tokens then 001 ; return list of m or None
    out=[]
    while True:
        if R=="001": out.append("E"); return out
        m=re.match(r"00((?:10)+)(?=00)",R)
        if not m: return None
        out.append(len(m.group(1))//2); R=R[m.end():]
def parseT(T):
    if T=="0001": return ("P",)
    for name,pre in (("Y","00010110"),("X","00010")):
        if T.startswith(pre):
            rest=T[len(pre):]
            m=re.match(r"((?:10)*)",rest); i=len(m.group(1))//2
            R=parseR(rest[m.end():])
            if R is not None: return (name,i,R)
    return None
