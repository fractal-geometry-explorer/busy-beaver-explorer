"""The exact two-list machine of the four T14 machines (README.md, "The two-list machine").

A configuration is taken when the head is in state D on a 0 with a 1 on its left (state names and direction of the
mirror image of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF). The tape left of the head is a stack of frames (z, b),
z zeros then b ones, the bottom one with z = INF; the tape from the head on is a list of runs of ones, each after a
single 0. `step` does one move and raises Halt when the machine halts.

    python3 twolist.py        check against the machine on random stacks and lists, and check the tidy states
"""
import collections, random

T = {
    (0, 0): (1, -1, 1),
    (0, 1): None,
    (1, 0): (1, -1, 2),
    (1, 1): (1, -1, 5),
    (2, 0): (1, 1, 3),
    (2, 1): (1, -1, 4),
    (3, 0): (1, 1, 1),
    (3, 1): (1, 1, 3),
    (4, 0): (0, -1, 1),
    (4, 1): (0, -1, 2),
    (5, 0): (1, -1, 0),
    (5, 1): (0, 1, 5),
}

INF = float('inf')
class Halt(Exception): pass
def go(st,R,s):
    """head going left in state s in 'C','E' at the right end of the ones of st[-1] (count may be 0 -> at zeros). R[-1] adjacent run."""
    while True:
        z,b=st[-1]
        while b>0:
            if s=='C': R[-1]+=1; s='E'
            else: R.append(0); s='C'
            b-=1
        st.pop()
        if s=='C': z-=1; R=_land(st,z,1,R); return
        # E on zero
        R.append(0); z-=1
        # now B on next cell to the left; adj run is R[-1]
        s=B(st,z,R)
        if s is None: return
def _land(st,z,nb,R):
    x=R.pop()
    if z==0: st[-1][1]+=nb+x
    else: st.append([z,nb+x])
    return R
def B(st,z,R):
    """B moving left; z zeros remain left of it (0: on ones of st[-1]). returns 'C' to continue zigzag on st[-1], or None if landed on D>."""
    while True:
        if z>0:
            R[-1]+=1; z-=1
            if z==0: return 'C'
            _land(st,z-1,1,R) # C writes 1 -> D>
            return None
        # B on a 1
        z0,c=st[-1]
        if c>=2:
            # F> turn: 1^{c-2} <C 111 R'   (E's zero becomes part of the run)
            x=R.pop()             # adjacent run (ones written since E's zero): x==0 when directly after E
            # cells: [1->0] F> 1 1^x 0 r..   -> zeros c: 1^{c-2} 0^{1+1+x} then the 0 of E: F0,A0,B0 -> 1 1 1
            nx=R.pop()
            k=2+x                 # zeros left of F when it reaches the 0
            st[-1][1]=c-2
            R.append(3+nx)
            # C at distance: k-2 zeros remain
            if k-2==0: 
                if c-2==0:
                    # C reads zero-run z0
                    st.pop(); _land(st,z0-1,1,R); return None
                return 'C'
            if c-2==0:
                st.pop(); _land(st,z0+k-3,1,R); return None
            _land(st,k-3,1,R); return None
        # c==1 : B writes 1, F on zero run z0
        st.pop(); R[-1]+=1
        if z0==1: raise Halt()
        R[-1]+=2; z=z0-2   # F0->1, A0->1, B continues
def step(st,a):
    z,b=st[-1]
    if not a:
        a.append(2); go(st,a,'E'); return
    x=a.pop(); 
    assert x>0
    nxt=a.pop() if a else 0
    if x==1: a.append(3+nxt); go(st,a,'C')
    elif x==2: st[-1][1]+=4+nxt
    else: st.append([x-2,4+nxt])


def cells(st,a):
    l=[]
    for z,b in st: l+= ([] if z==INF else [0]*z)+[1]*b
    return l
def run(st,a,n):
    G=400; l=cells(st,a); r=[]
    for x in a[::-1]: r+=[0]+[1]*x
    tp=[0]*G+l+r+[0]*G*2; pos=G+len(l); q=3
    for k in range(n):
        try: step(st,a)
        except Halt: h=True
        else: h=False
        # advance TM to next D0-after-1
        first=True
        while True:
            if not first and q==3 and tp[pos]==0 and tp[pos-1]==1: break
            first=False
            tr=T[(q,tp[pos])]
            if tr is None: return h,'halt',k
            w,d,q=tr; tp[pos]=w; pos+=d
        if h: return False,'model halts',k
        s=''.join(map(str,tp[:pos])).lstrip('0'); m=''.join(map(str,cells(st,a)))
        r=''.join(map(str,tp[pos:])).rstrip('0'); mr=''.join('0'+'1'*x for x in a[::-1])
        if s!=m or r!=mr: return False,(k,s,m,r,mr)
    return True,'run',n


def tidy(st, a):
    """The states that cannot halt before the list runs out."""
    if not a or a[0] % 4 != 2 or any(x % 4 != 1 for x in a[1:]):
        return False
    if any(z != INF and (z % 4 != 3 or b % 2 == 0) for z, b in st[:-1]):
        return False
    z, b = st[-1]
    if z == INF:
        return True
    if z % 4 == 3 and b % 2:
        return b > 1 or a[-1] > 1
    return z % 4 == 0 and b == 2 and a[-1] == 1


def main():
    rng = random.Random(3)
    count = collections.Counter()
    for _ in range(6000):
        st = [[INF, rng.randint(1, 6)]] + [[rng.randint(1, 9), rng.randint(1, 6)] for _ in range(rng.randint(0, 4))]
        a = [rng.choice((1, 2, 5, 6)) for _ in range(rng.randint(0, 6))]
        ok, how = run(st, a, 12)[:2]
        count[how if ok else 'DISAGREE'] += 1
    print('against the machine, 12 moves each:', dict(count))
    lengths, tried = collections.Counter(), 0
    while tried < 300000:
        st = [[INF, rng.randint(1, 9)]]
        st += [[3 + 4 * rng.randint(0, 2), 1 + 2 * rng.randint(0, 5)] for _ in range(rng.randint(0, 5))]
        if rng.random() < .3:
            st.append([4 * rng.randint(1, 3), 2])
        a = [rng.choice((2, 6, 10))] + [rng.choice((1, 1, 5, 9)) for _ in range(rng.randint(0, 6))]
        if not tidy(st, a):
            continue
        tried += 1
        n = len(a)
        step(st, a)
        if not tidy(st, a):
            lengths[(n, 'list empty' if not a else 'list not empty')] += 1
    print('moves from', tried, 'random tidy states that leave the tidy states, by list length:', dict(lengths))


if __name__ == '__main__':
    main()
