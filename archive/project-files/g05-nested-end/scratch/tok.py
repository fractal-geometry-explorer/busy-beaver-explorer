import re
def tk(T):
    out=[];s=T
    while s:
        m=re.match(r"(0*)((?:10)*)(1*)",s)
        z,a,o=m.group(1),m.group(2),m.group(3)
        if z: out.append("z%d"%len(z) if len(z)>1 else "z")
        if a: out.append("a%d"%(len(a)//2))
        if o: out.append("1"*len(o))
        s=s[m.end():]
    return " ".join(out)
