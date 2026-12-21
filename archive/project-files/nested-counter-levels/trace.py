import sys
P='/home/user/busy-beaver-explorer/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py'
sys.path.insert(0,P)
import cdigits as C
S=C.SPEC
def trace(cells,maxn=400,quiet=False):
    st=C.parse('B'+cells); T=0; out=[]
    for i in range(maxn):
        out.append(C.show(st))
        r=S.sweep(st,carry=C.CARRY)
        if r[0]!='ok':
            out.append('STOP '+r[0]+' '+str(r[1])[:60]); break
        st,T=r[1],T+r[2]
    return out
if __name__=='__main__':
    o=trace(sys.argv[1])
    print('\n'.join(o[-int(sys.argv[2]):] if len(sys.argv)>2 else o))
