"""Run the 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- step map (DeepMind, m013) from s0 for N macro steps,
then on to the next mD state, and print that configuration for m13.c / perturb2.py:
mode len(L) L... len(R) R... (top first; tokens L2 = 2, L5 = 5).  usage: python3 dump13.py 2000000 > c2m.txt"""
import sys
def step(mode,L,R):
        if mode=='D':
            n=len(L)
            if n==0: mode='AR'
            elif L[-1]==0: L.pop(); mode='AL'; R.append(2)
            elif L[-1]==1:
                if n==1: L[-1]=0; R.append(2)
                elif L[-2]==0: return None
                elif L[-2]==1:
                    if n==2: L.pop(); L[-1]=0
                    else: L.pop(); L.pop(); L[-1]+=3; L.append(0)
                else:
                    k=L[-2]-2; L.pop(); L[-1]=k+1; L.append(0); R.append(2)
            else:
                L[-1]-=2; mode='AR'
        elif mode=='AR':
            if not L: L.append(2); mode='AL'; R.append(2)
            elif L[-1]==0: L.pop(); mode='CR'
            elif L[-1]==1: L.pop(); mode='D'; R.append(2); R.append(2)
            else: k=L[-1]-2; L[-1]=k; L.append(2); mode='AL'; R.append(2)
        elif mode=='CR':
            if not L: mode='AR'; R.append(2)
            elif L[-1]==0: L.pop(); mode='BR'
            else: L[-1]-=1; mode='AR'; R.append(2)
        elif mode=='BR':
            if not L: L.append(2); mode='AR'
            elif L[-1]==0: L.pop(); mode='D'; R.append(5)
            else: k=L[-1]-1; L[-1]=k; L.append(2); mode='AR'
        elif mode=='AL':
            while R and R[-1]==5: R.pop(); L.append(4)
            if not R: mode='D'; R.append(2)
            else: R.pop(); mode='CL'
        elif mode=='CL':
            if not R: L.append(0); L.append(2); mode='AL'
            elif R[-1]==2: R.pop(); L.append(3); mode='AL'
            else: R.pop(); L.append(3); mode='AR'
        return mode

mode='D';L=[];R=[]
N=int(sys.argv[1]); M={'D':0,'AR':1,'CR':2,'BR':3,'AL':4,'CL':5}
for i in range(N): mode=step(mode,L,R)
while mode!='D': mode=step(mode,L,R)
print(M[mode],len(L),*L[::-1],len(R),*R[::-1])
