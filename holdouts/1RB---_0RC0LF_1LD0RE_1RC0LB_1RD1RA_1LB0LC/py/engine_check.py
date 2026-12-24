#!/usr/bin/env python3
"""Check the jump rule of lean/Engine.lean against a direct simulation.

usage: engine_check.py STEPS [DUMP]

Runs the machine STEPS steps from blank tape, cell by cell.  Each time the tape has the boundary shape that the
jump rule reads (state B on `0 1`, `1 1` on the left, the entries and an odd counter on the right, an odd
complemented entry on the left), it predicts the tape after one conveyor step and waits for the run to reach it.
Prints how many conveyor steps were confirmed and how many steps of the run they cover.

With DUMP (the output of `lean --run lean/EngineRun.lean N A dump`), the configurations the Lean run printed
after its jumps are looked for in the direct run, in order: each must occur, after the one before it.  (The two
runs do not count the same moves: the Lean run also crosses some of these shapes by its general crossing rule.)
"""
import sys

T = {'A': [(1, 1, 'B'), None], 'B': [(0, 1, 'C'), (0, -1, 'F')], 'C': [(1, -1, 'D'), (0, 1, 'E')],
     'D': [(1, 1, 'C'), (0, -1, 'B')], 'E': [(1, 1, 'D'), (1, 1, 'A')], 'F': [(1, -1, 'B'), (0, -1, 'C')]}


def parse(tape,pos,lo,hi):
    # returns predicted (left cells nearest-first up to lo, right cells to hi) after one conveyor step, or None
    p=pos-1
    if not(tape[p]==1 and tape[p-1]==1): return None
    p-=2; m=0; p0=p
    def at(p,cells): return all(tape[p-i]==c for i,c in enumerate(cells))
    while at(p,(0,1,1)): m+=1; p-=3
    x=None
    if m>=2 and m%2==0 and at(p,(1,0,1,1,0,1,1)):      # conveyor_step
        x=(m-2)//2; lead=[1,1,0,1,1]; L1end=p-7
    elif m>=2 and m%2==0 and at(p,(1,0,1,1,1)):        # conveyor_step_z
        x=(m-2)//2; lead=[1,1,1]; L1end=p-5
    elif at(p0,(1,0,1,1,1)):                           # ext_step
        x=-1; lead=[1,1,1]; L1end=p0-5
    if x is None: return None
    q=pos
    if not(tape[q]==0 and tape[q+1]==1): return None
    q+=2
    def cnt(q):
        m=0
        while tape[q]==0 and tape[q+1]==0 and tape[q+2]==1: m+=1; q+=3
        return m,q
    m,q=cnt(q)
    if m%2==0: return None
    y=(m-1)//2; groups=[]
    while True:
        if tape[q]==0 and tape[q+1]==0:
            m,q2=cnt(q+1)
            if m%2==0 or m<3: return None   # 0-entries on the right are not covered in Lean yet
            groups.append(m); q=q2
        elif tape[q]==0 and tape[q+1]==1:
            q+=2; break
        else: return None
    if len(groups)<2: return None
    m,q=cnt(q)
    if m%2==0: return None
    if any(tape[q:hi+2]): return None
    # predicted: left nearest-first = 1,1,0,1,1,L1 ; right
    right=[0,1]+[0,0,1]*(2*x+3)+[0]+[0,0,1]*(2*y+3)
    for g in groups: right+= [0]+[0,0,1]*g
    right+=[0,1]+[0,0,1]*(m-2)
    left=lead+[tape[i] for i in range(L1end,lo-1,-1)]
    if m==1:
        # End.lean then Turn.lean: the step that finishes the counter, the pass right and the turnaround
        ts=[(g-3)//2 for g in [2*y+3]+groups]
        rd=left[2:][::-1]+[1,1,1,0]+[1,1,0,1,1,0]*(x+1)+[1]
        for t in ts[:-2]: rd+=[1,0,1,1,0,1,1,1,0,1]+[1,0,1,1,0,1]*t
        rd+=[1,0,1,1,0,1,1,1]
        return rd[::-1],[0,1]+[0,0,1]*(2*ts[-1]+8*ts[-2]+13),len(groups),m
    return left,right,len(groups),m


def parse_start(tape,pos,lo,hi):
    # Start.lean: the boundary the turnaround leaves (the counter is the only entry on the right, four blocks
    # (011)^(2m+3) 1 on the left) and the boundary shape after the start-up
    p=pos-1
    for c in (1,1,1,0,1,1,0,1,1):
        if tape[p]!=c: return None
        p-=1
    bl=[]
    for _ in range(4):
        g=0
        while tape[p]==0 and tape[p-1]==1 and tape[p-2]==1: g+=1; p-=3
        if g%2==0 or g<3 or tape[p]!=1: return None
        bl.append((g-3)//2); p-=1
    x,k,i,j=bl
    q=pos
    if not(tape[q]==0 and tape[q+1]==1): return None
    q+=2; m=0
    while tape[q]==0 and tape[q+1]==0 and tape[q+2]==1: m+=1; q+=3
    if m%2==0 or m<5 or any(tape[q:hi+2]): return None
    left=[1,1,0,1,1]+[0,1,1,0,1,1]*j+[0,1,1,1]+[tape[t] for t in range(p,lo-1,-1)]
    right=[0,1]+[0,0,1]*(2*i+3)+[0]+[0,0,1]*(2*k+5)+[0]+[0,0,1]*(2*x+7)+[0,1]+[0,0,1]*m
    return left,right


def parse_shift(tape,pos,lo,hi):
    # Start.lean, shift_gen: 1 1 D> 0 1 (001)^g1 1 (001)^g2 0 (001)^g3, g1 and g2 even (0 allowed), g3 odd
    if not(tape[pos-1]==1 and tape[pos-2]==1 and tape[pos]==0 and tape[pos+1]==1): return None
    def cnt(q):
        m=0
        while tape[q]==0 and tape[q+1]==0 and tape[q+2]==1: m+=1; q+=3
        return m,q
    g1,q=cnt(pos+2)
    if g1%2 or tape[q]!=1: return None
    g2,q=cnt(q+1)
    if g2%2: return None
    old=[tape[t] for t in range(pos-3,lo-1,-1)]
    if g2>=2 and not any(tape[q:hi+2]):
        # transfer_end_gen: nothing follows the two entries; the refill leads to the boundary of the start-up
        return [1,1,1]+old,[0,1]+[0,0,1]*(4*g1+g2+3),'B'
    if tape[q]!=0: return None
    if g2>=2 and tape[q+1]==1 and tape[q+2]==0 and tape[q+3]==0 and tape[q+4]==1:
        # term_turn_gen: the terminator `0 1` and a counter follow; both entries become blocks, head at the counter
        left=[1,1]+[0,1,1]*g2+[1]+[0,1,1]*g1+[0,1,1,1]+old
        return left,list(tape[q+2:hi+1]),'C',3*g1+9*g2+5
    if g2>=2 and tape[q+1]==1 and not any(tape[q+2:hi+2]):
        # term_empty_gen: the terminator and nothing else; the head comes back over both entries in state F
        return old,[1]+[0,0,1]*(g1+1)+[0]+[0,0,1]*(g2+1),'F',6*g1+12*g2+12
    g3,q=cnt(q+1)
    if g3%2==0: return None
    left=[1,1]+[0,1,1]*(g1+1)+[1]+old
    right=[0,1]+[0,0,1]*g2+[1]+[0,0,1]*(g3-1)+list(tape[q:hi+1])
    return left,right,'D'


SWEEP = {('C', 0): 'D', ('D', 1): 'B', ('B', 1): 'F', ('F', 0): 'B', ('F', 1): 'C'}


def parse_sweep(tape,pos,lo,hi,st):
    # the complementing pass to the left: every step moves left and writes the complement (Sweep.lean)
    n=0; q=st; p=pos
    while (q,tape[p]) in SWEEP and p>lo-3:
        q=SWEEP[(q,tape[p])]; p-=1; n+=1
    if n<12: return None
    left=[tape[t] for t in range(p-1,lo-1,-1)]
    right=[tape[p]]+[1-tape[t] for t in range(p+1,pos+1)]+list(tape[pos+1:hi+1])
    return left,right,q,n


SWEEP_R = {('A', 0): ('B', 1), ('B', 0): ('C', 0), ('C', 1): ('E', 0), ('D', 0): ('C', 1), ('E', 0): ('D', 1),
           ('E', 1): ('A', 1)}


def parse_sweep_r(tape, pos, lo, hi, st):
    # the pass to the right: the six right-moving transitions (Sweep.lean, swR_spec)
    n = 0
    q = st
    p = pos
    out = []
    while (q, tape[p]) in SWEEP_R and p < hi + 3:
        q, b = SWEEP_R[(q, tape[p])]
        out.append(b)
        p += 1
        n += 1
    if n < 12:
        return None
    left = out[::-1] + [tape[t] for t in range(pos - 1, lo - 1, -1)]
    return left, list(tape[p:hi + 1]), q, n


def trim(l):
    l = list(l)
    while l and l[-1] == 0:
        l.pop()
    return l


def main():
    n = int(sys.argv[1])
    dump = []
    if len(sys.argv) > 2:
        for line in open(sys.argv[2]):
            f = line.rstrip('\n').split(' ')   # an empty side is an empty field
            if f and f[0] == 'J':
                dump.append((bytes(map(int, f[2].rstrip('0'))), bytes(map(int, (f[3] if len(f) > 3 else '').rstrip('0')))))
    nxt = dump[0] if dump else None
    size = 400000
    tape = bytearray(size)
    pos = size // 2
    st = 'A'
    lo = hi = pos
    steps = 0
    pred = None
    conv = covered = t0 = 0
    chain = longest = 0
    compared = 0
    while steps < n:
        if nxt is not None and tape[pos:pos + 6] == nxt[1][:6] + bytes(6 - len(nxt[1][:6])) and \
                tape[pos - 4:pos] == bytes(4 - len(nxt[0][:4])) + nxt[0][:4][::-1]:
            if bytes(trim(tape[i] for i in range(pos - 1, lo - 1, -1))) == nxt[0] and \
                    bytes(trim(tape[pos:hi + 1])) == nxt[1]:
                compared += 1
                nxt = dump[compared] if compared < len(dump) else None
        if pred is None or ((st == 'B' or st == 'D') and tape[pos] == 0) or pred[3] == steps:
            if pred is not None and pred[2] == st and (pred[3] is None or pred[3] == steps):
                left = trim(tape[i] for i in range(pos - 1, lo - 1, -1))
                right = trim(tape[pos:hi + 1])
                if left == trim(pred[0]) and right == trim(pred[1]):
                    conv += 1
                    chain += 1
                    longest = max(longest, chain)
                    covered += steps - t0
                    pred = None
            if pred is None:
                r = None
                if st == 'B':
                    r = parse(tape, pos, lo, hi) or parse_start(tape, pos, lo, hi)
                elif st == 'D':
                    r = parse_shift(tape, pos, lo, hi)
                if r is None:
                    r = parse_sweep(tape, pos, lo, hi, st) or parse_sweep_r(tape, pos, lo, hi, st)
                    sweep = True
                else:
                    sweep = False
                if r:
                    pred = (r[0], r[1], r[2] if sweep or st != 'B' else 'B',
                            steps + r[3] if (sweep or st != 'B') and len(r) > 3 else None)
                    t0 = steps
                else:
                    chain = 0
        tr = T[st][tape[pos]]
        if tr is None:
            print('HALT at step', steps)
            break
        tape[pos] = tr[0]
        pos += tr[1]
        st = tr[2]
        steps += 1
        lo = min(lo, pos)
        hi = max(hi, pos)
    print('steps', steps, ' conveyor steps confirmed', conv, ' steps they cover', covered,
          ' longest chain', longest, ' tape', hi - lo + 1)
    if dump:
        print('configurations of the Lean run found in order:', compared, 'of', len(dump))


if __name__ == '__main__':
    main()
