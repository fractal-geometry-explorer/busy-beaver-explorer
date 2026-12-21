import sys, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/py')
import epochs
def name(t):
    for j in range(0,40):
        if t=="00111101111"+"001111"*j+"001": return "F1(%d)"%j
        if t=="0011110111101111"+"001111"*j+"000111": return "F2(%d)"%j
    return {"0011110111110111":"S0","001111011110111":"S3","0011110111100111":"S4","00111101111001100111":"S5","0011110111110011110111":"S6","0011110111101111001":"S7"}.get(t,t)
if __name__=="__main__":
    fam=sys.argv[1]; j=int(sys.argv[2]); n0=int(sys.argv[3]); n1=int(sys.argv[4])
    t = "00111101111"+"001111"*j+"001" if fam=="F1" else "0011110111101111"+"001111"*j+"000111"
    for n in range(n0,n1):
        r=epochs.next_epoch(n,t,steps=10**11)
        print(fam,j,n,name(r[2]) if len(r)>1 else r[0], r[1]-8*n if len(r)>1 else "", flush=True)
