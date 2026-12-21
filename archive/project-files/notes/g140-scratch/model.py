import sys
# token model of a reset of 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB
# left tokens: 'z','x','P' (parked cursor), plus ('Q',q) partial region marker handled as x's
def reset(L, verbose=False):
    # L: digits after the leading 1, trigger 1 removed. lead behaves as a digit 2.
    left=['z']
    for d in L[:-1]:
        left += ['z']+['x']*(d-2)
    C=2*L[-1]-1
    level=0
    while True:
        level+=1
        p=-1; out=[]   # out: emitted digits, in emission order (rightmost first)
        free=False
        while left:
            if C==0:
                if free: break
                free=True
            else: C-=1
            t=left.pop()
            if t=='x': p+=3
            elif t=='z': out.append(p+5); p=-1
            elif t=='P':
                # merge: parked cursor together with the next z to its left
                r=0
                while left and left[-1]=='x': left.pop(); r+=1
                if left and left[-1]=='z': left.pop()
                p+=r+5
            elif t=='Pm':   # parked with partial -1 ("x 1")
                p+=4
            if free: break
        if verbose: print('level',level,'C',C,'p',p,'out',out[::-1],'left',''.join(t if isinstance(t,str) else '?' for t in left)[-60:])
        if not left and not (C==0 and free):
            # finished
            res=[1]+out[::-1]+[C+1]
            return res
        if not left:
            res=[1]+out[::-1]+[C+1]; return res
        # run out: park
        D=out[0]; rest=out[1:][::-1]   # left-to-right outputs except the rightmost
        C=2*D-1
        if p>=0: left += ['P']+['x']*p
        else: left += ['Pm']
        for v in rest:
            left += ['z']+['x']*(v-2)
        # the z of the first rest digit adjacent to Pm is fused (see reset 3)
        if p<0 and rest:
            i=len(left)-sum(1+(v-2) for v in rest)
            assert left[i]=='z'; del left[i]
def comp(l):
    o=[]
    for d in l:
        if o and o[-1][0]==d: o[-1][1]+=1
        else: o.append([d,1])
    return ' '.join(f'{d}^{k}' if k>1 else str(d) for d,k in o)
def ex(s):
    o=[]
    for t in s.split():
        if '^' in t: a,b=t.split('^'); o+=[int(a)]*int(b)
        else: o.append(int(t))
    return o
DATA=[("1 2 1","1 4 3"),("1 2^2 4 1","1 4^3 5"),("1 2^4 4^3 1","1 4^2 14 10 28 2"),("1 2 4^2 14 10 28 1","1 4^2 10^2 40 28 26"),
("1 2^25 4^2 10^2 40 28 1","1 4^26 10 84 82 153"),("1 2^152 4^26 10 84 82 1","1 4^153 10 38 28^23 82 98"),
("1 2^97 4^153 10 38 28^23 82 1","1 4^98 10^78 38 28^73 82 528 730^4 2200 23570 19684^2 16031"),
("1 2^16030 4^98 10^78 38 28^73 82 528 730^4 2200 23570 19684^2 1","1 4^16031 10^98 28^78 112 82^73 244 1582 2188^4 187648 34287"),
("1 2^34286 4^16031 10^98 28^78 112 82^73 244 1582 2188^4 187648 1","1 4^34287 10^16031 28^98 82^78 334 244^73 730 4744 6562^4 273332")]
v='-v' in sys.argv
for i,(a,b) in enumerate(DATA):
    A=ex(a); r=reset(A[1:-1], verbose=v)
    print(i+1, 'OK' if r==ex(b) else 'XX', comp(r)[:150], '' if r==ex(b) else ' | want '+b[:150])
