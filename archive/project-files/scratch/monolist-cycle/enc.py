import sys,re
def enc(tape):
    t=tape.replace('|','').strip('0')
    assert t.startswith('1')
    out=[];i=0
    W=[('1110','d'),('110','c')]
    while i<len(t):
        for w,n in W:
            if t.startswith(w,i): out.append(n); i+=len(w); break
        else: out.append(t[i]); i+=1
    s=''.join(out)
    return s
def rle(s): return re.sub(r'(d|c)\1+',lambda m:m.group(1)+'^%d'%len(m.group(0)),s)
if __name__=='__main__':
    for line in open(sys.argv[1]):
        p=line.split(); s=enc(p[3])
        print(p[0], rle(s)[:int(sys.argv[2])], '...', rle(s)[-40:])
