import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
def build(s, rs):
    R=''.join('0'+'01'*r for r in rs)
    return S.build(s), R
def parse_right(tape,h):
    """tape[h:] as 0 (01)^r1 0 (01)^r2 ... ; None if not of that shape"""
    w=''.join(map(str,tape[h:])).rstrip('0')
    rs=[]; i=0
    while i<len(w):
        if w[i]!='0': return None
        i+=1; r=0
        while w[i:i+2]=='01': r+=1; i+=2
        rs.append(r)
    return rs
def events(s, rs, maxst=10**7, maxev=50, k=2):
    L,R=build(s,rs); pad=3000
    tape=[0]*pad+[int(c) for c in L]+[int(c) for c in R]+[0]*6000
    h,q,st=pad+len(L),'C',0; out=[]
    while st<maxst:
        if st>0 and q=='C' and tape[h]==0 and tape[h+1]==0:
            pr=parse_right(tape,h)
            if pr is not None:
                out.append((st,S.parse_stack(tape,h),pr))
                if len(out)>=maxev: return out
        t=S.T[(q,tape[h])]
        if t is None: out.append((st,"HALT")); return out
        if h<=0 or h>=len(tape)-3: out.append((st,"EDGE")); return out
        tape[h]=t[0]; h+=t[1]; q=t[2]; st+=1
    return out
if __name__=='__main__':
    for e in events(eval(sys.argv[1]), eval(sys.argv[2]), maxev=int(sys.argv[3]) if len(sys.argv)>3 else 6): print(e)
