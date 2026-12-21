import sys
sys.path.insert(0,'/tmp/w')
from acc2 import parse
T=parse('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
def round_(u,maxsteps=10**8):
    tape=[0,1]+list(u)+[0]*10; pos=2; q=1; steps=0
    # call: enter state B at pos 2 (cell after '10' prefix) -- mimic acc2 seg1 with K=1 on [1,0]+r
    while steps<maxsteps:
        if pos<0: return ('exit',q,pos,steps,tape)
        if pos>=len(tape): tape+= [0]*1000
        tr=T[(q,tape[pos])]
        if tr is None: return ('HALT',steps)
        w,d,q2=tr; tape[pos]=w; pos+=d; q=q2; steps+=1
    return ('limit',steps)
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
seq=sys.argv[1].split()
r='10101010'+''.join(W[c] for c in seq)+'100101'
res=round_([1,0]+[int(c) for c in r])
print(res[:4], ''.join(map(str,res[4]))[:300] if res[0]=='exit' else '')
