M="1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---"
def parse(m):
    T={}
    for s,grp in enumerate(m.split('_')):
        for r in range(2):
            t=grp[3*r:3*r+3]
            if t[2]=='-': continue
            T[(s,r)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
T=parse(M)
def rle(tape,lo,hi,head,st):
    out=[];i=lo
    while i<=hi:
        if i==head:
            out.append("%s>%d"%("ABCDEF"[st],tape.get(i,0)));i+=1;continue
        v=tape.get(i,0);j=i
        while j<=hi and j!=head and tape.get(j,0)==v: j+=1
        n=j-i
        out.append(str(v) if n==1 else "%d^%d"%(v,n));i=j
    return " ".join(out)
