# list model for 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE (heuristic, sweep resolution)
import sys
def run(xs, marks, phase, sweeps, thr=3, log=True):
    # xs: list of numbers; marks: sorted list of marker positions p (marker between xs[p-1] and xs[p])
    t=0; ev=[]
    while t<sweeps:
        if not marks: ev.append((t,"NOMARK",xs[:6])); break
        p=marks[-1]; k=len(xs)-p
        if phase[p]==1: xs[p-1]-=1
        else: xs[p]-=1
        phase[p]^=1
        for i in range(2,k):  # b_i = xs[p+i-1]
            xs[p+i-1]+= 1 if i%2==0 else -1
        xs[-1]+=2
        t+=1
        # events
        if xs[p-1]<=thr or xs[p]<=thr:
            which = p-1 if xs[p-1]<=thr else p
            ev.append((t,'E2',xs[which],p, xs[max(0,p-3):p+3]))
            del xs[which]; marks.pop(); del phase[p]
            # shift markers right of which: none (it was rightmost)
            xs.append(4)
            continue
        for i in range(3,k,2):
            j=p+i-1
            if xs[j]<=thr:
                ev.append((t,'E1',i,xs[j-1:j+2]))
                del xs[j]; marks.append(j); phase[j]=1
                xs.append(4); break
    return t,ev
if __name__=='__main__':
    xs=[211,7,52,971,1145,2187,615,1654,1365,3455,3641,2674,2936,13047,1023,389,4]
    marks=[1,3,7]; phase={1:1,3:0,7:1}
    t,ev=run(xs,marks,phase,int(sys.argv[1]))
    for e in ev: print(e)

def run1(xs,marks,phase,thr=3):
    # run until the first event, apply it, return (sweeps, event)
    t=0
    while True:
        if not marks: return t,'NOMARK'
        p=marks[-1]; k=len(xs)-p
        if phase[p]==1: xs[p-1]-=1
        else: xs[p]-=1
        phase[p]^=1
        for i in range(2,k):
            xs[p+i-1]+= 1 if i%2==0 else -1
        xs[-1]+=2
        t+=1
        if xs[p-1]<=thr or xs[p]<=thr:
            which = p-1 if xs[p-1]<=thr else p
            del xs[which]; marks.pop(); del phase[p]
            xs.append(4)
            return t,('E2','a' if which==p-1 else 'b1')
        for i in range(3,k,2):
            j=p+i-1
            if xs[j]<=thr:
                del xs[j]; marks.append(j); phase[j]=1
                xs.append(4); return t,('E1',i)
