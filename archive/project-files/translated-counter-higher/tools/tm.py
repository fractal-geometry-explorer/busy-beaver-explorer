# plain TM simulator on run-length-free tape (dict), for local studies
TMS="1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA"
def table(s=TMS):
    T={}
    for q,part in enumerate(s.split('_')):
        for b in range(2):
            x=part[3*b:3*b+3]
            T[(q,b)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
    return T
def expand(spec):
    out=[]
    for t in spec.split():
        s,n=t.split('^'); out+= [int(s)]*int(n)
    return out
def rle(cells):
    out=[];
    for c in cells:
        if out and out[-1][0]==c: out[-1][1]+=1
        else: out.append([c,1])
    return ' '.join(f"{a}^{b}" for a,b in out)
