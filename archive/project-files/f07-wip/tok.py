import sys,re
def rle(xs):
    out=[];i=0
    while i<len(xs):
        j=i
        while j<len(xs) and xs[j]==xs[i]: j+=1
        out.append(xs[i] if j-i==1 else f"{xs[i]}x{j-i}"); i=j
    return ' '.join(out)
def Rform(s):
    # runs of ones separated by zeros; print run lengths, zero-gap if !=2 as /g
    toks=[]
    for m in re.finditer(r'(1+)(0*)',s.lstrip('0')):
        a=len(m.group(1)); z=len(m.group(2))
        toks.append(str(a) if z==2 or m.end()==len(s.lstrip('0')) else f"{a}/{z}")
    return rle(toks)
def Lform(s):
    # split into maximal alternating stretches; boundary type by repeated symbol
    toks=[];i=0
    while i<len(s):
        j=i
        while j+1<len(s) and s[j+1]!=s[j]: j+=1
        toks.append(f"{s[i]}{j-i+1}")
        i=j+1
    return rle(toks)
if __name__=='__main__':
    f=Rform if sys.argv[1]=='R' else Lform
    for line in sys.stdin:
        p=line.split()
        if len(p)<4: print(line.strip()); continue
        print(p[0],p[1],p[2],f(p[3]))
