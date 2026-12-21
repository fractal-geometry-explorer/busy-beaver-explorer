import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF/py')
import accel, os
os.environ['TMFROM']='/tmp/tmfrom'
accel.tmf()
def big(s,v,ws,maxs=10**8):
    return accel.direct(accel.ztape(s,v,ws),maxs)
if __name__=='__main__':
    for s in range(3,10):
        for v in range(1,2**(s-1),2):
            for b in (4,5):
                d,x=big(s,v,((2**b-1,b),))
                if x and x[0]=='X':
                    print(s,v,format(v,'0%db'%(s-1)),b,d,'k=',x[1],[(bin(N)[2:][::-1],bb) for N,bb in x[2]])
                else: print(s,v,b,d,x)
