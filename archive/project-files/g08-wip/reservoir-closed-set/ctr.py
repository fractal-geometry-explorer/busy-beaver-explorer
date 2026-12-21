"""Synthetic starts inside the counter regime of an S1 epoch.
tape = A> 0 111 (00111)^a 1 (001)^c 11100111 (001)^d 11 TOKENS 0011110011 (001111)^k 00111
TOKENS over {0: 001, 1: 00111}.  Prints for each start the first epoch record or HALT."""
import sys, itertools, subprocess, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/py')
import epochs
def run(a,c,d,bits,k,steps=2*10**10):
    tape = "0111" + "00111"*a + "1" + "001"*c + "11100111" + "001"*d + "11" + "".join("00111" if b=="1" else "001" for b in bits) + "0011110011" + "001111"*k + "00111"
    for r in epochs.records(steps, tape):
        return r
if __name__=="__main__":
    L0,L1,seed,part,nparts=map(int,sys.argv[1:6]); legit = "-l" in sys.argv
    random.seed(seed); i=0
    for L in range(L0,L1+1):
        for bits in itertools.product("01",repeat=L):
            b="".join(bits)+("00" if legit else "")
            for k in range(0,8):
                i+=1
                if i%nparts!=part: continue
                a=random.randrange(20,40); c=random.randrange(20,40); d=random.randrange(20,40)
                r=run(a,c,d,b,k)
                print(a,c,d,b,k,*r,flush=True)
