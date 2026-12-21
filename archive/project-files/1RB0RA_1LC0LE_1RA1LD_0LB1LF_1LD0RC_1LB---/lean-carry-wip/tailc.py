import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, STATES, canon
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
TAILS=['11011011011011110110111001101101110011','11011011010111111','1111111110010010011011011100100110110111001101101110011','1101101101101111100100100100110110111001101101110011','110110110110111101101110010011011011010111111','111111111001001001101101101101111011011010111111','110110111001101101110011']
def ex(s):
    c=Config.parse(s); tr=[]
    try: run(M,c,lambda c:False,max_moves=500000,trace=tr,rotate=True)
    except TouchContext as e: return str(e),(tr[-1][2] if tr else c)
    except Exception as e: return type(e).__name__+str(e)[:40],(tr[-1][2] if tr else c)
Z0="0 (001)^c+5 0 0 1 0"; Z1="1 0 (010)^c+5 0 1 0 0 1 0"
for i,t in enumerate(TAILS):
    b=' '.join(t)
    for pre,name in (('', 'tail'),(Z0,'Z0+tail'),(Z1,'Z1+tail')):
        r,c=ex(f"X {pre} A> {b} 0^inf")
        print(i,name,r,STATES[c.state],''.join(str(x) if isinstance(x,int) else f' {x} ' for x in c.right), c.steps)
