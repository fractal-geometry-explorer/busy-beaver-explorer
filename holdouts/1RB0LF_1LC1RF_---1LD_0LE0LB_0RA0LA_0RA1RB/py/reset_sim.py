"""A reset of 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB as a map on digit lists (empirical rule, not proved).

At every left-end visit of D the tape is a digit list [1, d2, ..., dk] (see digits.py).  While the last digit is
at least 2, a round trip inserts a 2 after the first digit and takes 1 off the last (proved in lean/Round.lean).
When the last digit is 1 a reset starts.  This file describes a reset in terms of words of the tape:

  z = 0101111, x = 011; a digit d >= 2 is the word z x^(d-2) (the leading 1 acts as a digit 2: a bare z).

A cursor `0 1` walks left from the right end, one bounce at a time; each bounce eats one word.  It carries a
partial p (start -1): an x adds 3, a z emits the digit p+5 and resets p to -1, so an untouched digit d comes out
as 3d-2.  A counter, 2*d_m - 1 where d_m is the digit before the trigger 1, allows that many bounces plus one.
When it runs out the cursor parks (marker P with its partial stored as p x's, or Pm when p = -1), the rightmost
digit D emitted in that phase becomes the new counter 2D-1, and the other emitted digits go back on the tape to
be eaten again.  An active cursor meeting a park P eats the r x's left of it and its z in one bounce (p += r+5);
meeting Pm adds 4.  When the cursor reaches the left end the list is [1] + emitted digits + [counter + 1].
Two rarer events, met first at resets 21 and 229, are a park meeting an older park (P-on-P, P-on-P-on-P below).

Status: heuristic.  The rule reproduces resets 1 to 9 of the run and predicted reset 10 exactly before it was
read off rsim.py (ending at step 1,837,925,077,378,067).  Every sub-case used by the orbit was checked against
direct simulation (reset_check.py, dsim.c) on random small digit lists.  The rule is NOT right for every digit
list: some inputs give events marked untested below (P-no-z with Pm under it, free-empty, no output in a phase,
Pm with nothing else emitted, a P merge that eats the leading z and keeps a partial), and some of those inputs
halt, e.g. [1, 2, 8, 3, 6, 8, 1] halts after 284,456 steps.  The orbit from the blank tape never meets them in the first 2,999 resets (python3 reset_sim.py chain 600;
end-partial was added later and checked to reset 2,347).

usage: python3 reset_sim.py check            # resets 1..10 from the recorded lists
       python3 reset_sim.py chain SECONDS    # follow the orbit reset after reset; stop at an untested event
"""
import sys
import time
import collections

UNTESTED = {'P-no-z', 'free-empty', 'Pm-norest', 'P-into-D', 'end-partial'}

LAST_EVENTS = []
PHASE_START = None   # if set, called as PHASE_START(stack, C) at the start of every phase (halt_check.py distance)


class Odd(Exception): pass

def run_phase(stack, R, events):
    """One phase: the cursor starts at the right end with partial -1 and R bounces (counter + 1).  Changes
    stack in place; returns the bounces left, the partial, and the digits emitted (runs, in order)."""
    p=-1; out=[]
    def emit(v,k):
        if k<=0: return
        if out and out[-1][0]==v: out[-1][1]+=k
        else: out.append([v,k])
    while stack and R>0:
        top=stack[-1]; t=top[0]
        if t=='X':
            m=min(top[1],R); p+=3*m; R-=m; top[1]-=m
            if top[1]==0: stack.pop()
        elif t=='Z':
            if len(stack)==1:
                events.append(('lead',R))   # the leading z is eaten with R bounces left
            R-=1; emit(p+5,1); p=-1; stack.pop()
        elif t=='D':
            d,k=top[1],top[2]
            f=0 if p!=-1 else min(k,R//(d-1))
            if f>0:
                emit(3*d-2,f); R-=f*(d-1); top[2]-=f
                if top[2]==0: stack.pop()
            else:  # split one copy into z + x^(d-2)
                top[2]-=1
                if top[2]==0: stack.pop()
                stack.append(['Z'])
                if d>2: stack.append(['X',d-2])
        elif t=='P':
            R-=1; stack.pop(); r=0
            while stack and stack[-1][0] in ('X','D'):
                if stack[-1][0]=='X': r+=stack.pop()[1]
                else:
                    events.append(('P-into-D',stack[-1][1])); d=stack[-1][1]
                    if d==2: break
                    stack[-1][2]-=1
                    if stack[-1][2]==0: stack.pop()
                    stack.append(['Z']); stack.append(['X',d-2])
            if stack and stack[-1][0]=='Z': stack.pop()
            elif stack and stack[-1][0]=='P':
                # P meets an older park P2: close the digit P2 was eating, leave the stretch down to the
                # next older park untouched, and let that park carry on with its stored partial
                events.append(('P-on-P',)); R+=1   # this bounce is not counted
                stack.pop(); r2=0
                while stack and stack[-1][0]=='X': r2+=stack.pop()[1]
                if stack and stack[-1][0]=='P':
                    # a third park right under: carry on from it as an ordinary cursor
                    events.append(('P-on-P-on-P',)); stack.pop(); p=p+r+r2+2
                    continue
                if not stack or stack[-1][0]!='Z': raise Odd(('no z under P-on-P',stack,p,r,r2,[list(o) for o in out],R))
                stack.pop()
                emit(p+r+r2+4,1)
                raw=[]
                while stack and stack[-1][0] not in ('P','Pm'): raw.insert(0,stack.pop())
                b=0
                if stack and stack[-1][0]=='P':
                    while raw and raw[0][0]=='X': b+=raw.pop(0)[1]
                digs=[]
                if stack and stack[-1][0]=='Pm':
                    digs.append([2,1]); events.append(('P-on-P-resume-Pm',))
                elif stack: events.append(('P-on-P-resume-P',))
                else: events.append(('P-on-P-end',)); p = -1   # the partial went into the digit
                for it in raw:
                    if it[0]=='Z': digs.append([2,1])
                    elif it[0]=='X':
                        if not digs or digs[-1][1]!=1: raise Odd(('X after run',raw))
                        digs[-1][0]+=it[1]
                    elif it[0]=='D': digs.append([it[1],it[2]])
                for v,k in reversed(digs): emit(v,k)
                if stack:
                    t2=stack.pop()[0]
                    p = b if t2=='P' else -1
                continue
            else: events.append(('P-no-z',stack[-1][0] if stack else None))
            p+=r+5
        elif t=='Pm':
            R-=1; p+=4; stack.pop()
    return R, p, out


def reset_runs(mid):
    """mid: runs [(d,k)] strictly between the leading 1 and the trigger 1 (spatial order)."""
    runs=[list(r) for r in mid]
    dlast=runs[-1][0]; runs[-1][1]-=1
    if runs[-1][1]==0: runs.pop()
    stack=[['Z']]+[['D',d,k] for d,k in runs]
    global LAST_EVENTS
    C=2*dlast-1; phases=0; events=[]
    LAST_EVENTS = events   # kept when an Odd is raised
    while True:
        phases+=1
        if PHASE_START: PHASE_START(stack, C)
        R, p, out = run_phase(stack, C+1, events)
        if not stack and R>0:
            if p>=0:
                # the cursor ate the leading z inside a P merge and kept a partial p: D reaches the left end with
                # x^(p+1) in front of the digits, which is not digit form (end-partial; the result below drops
                # those x's, and the next round trip makes them a digit p+3 instead of a 2)
                events.append(('end-partial',p))
            res=[[1,1]]
            for v,k in reversed(out):
                if res[-1][0]==v: res[-1][1]+=k
                else: res.append([v,k])
            last=max(R-1,0)+1
            if res[-1][0]==last: res[-1][1]+=1
            else: res.append([last,1])
            return res,phases,events
        if not stack: events.append(('free-empty',))
        if not out: raise Odd(('no output in phase',phases,p,stack[-3:]))
        D=out[0][0]; out[0][1]-=1
        if out[0][1]==0: out.pop(0)
        C=2*D-1
        if p>=0:
            stack.append(['P'])
            if p>0: stack.append(['X',p])
        else:
            stack.append(['Pm']); events.append(('Pm-rest' if out else 'Pm-norest',phases))
        first=True
        for v,k in reversed(out):
            if first and p<0:
                if v>2: stack.append(['X',v-2])
                k-=1
            first=False
            if k>0: stack.append(['D',v,k])

def show(runs):
    return ' '.join(f"{d}" if k==1 else f"{d}^{k}" for d,k in runs)

def parse(s):
    r=[]
    for w in s.split():
        d,_,k=w.partition('^'); r.append([int(d),int(k or 1)])
    return r

def simple(runs):
    """apply simple phases until last digit is 1; returns new runs and number of phases"""
    c=runs[-1][0]; n=c-1
    new=[[1,1]]
    if n>0: new.append([2,n])
    for d,k in runs[1:-1]:
        if new[-1][0]==d: new[-1][1]+=k
        else: new.append([d,k])
    new.append([1,1]); return new,n


RECORDED = [  # (before, after) for resets 1..10: py/resets.py (rsim.py), reset 10 read with MAXWIDTH 1.2e8
    ("1 2 1", "1 4 3"),
    ("1 2^2 4 1", "1 4^3 5"),
    ("1 2^4 4^3 1", "1 4^2 14 10 28 2"),
    ("1 2 4^2 14 10 28 1", "1 4^2 10^2 40 28 26"),
    ("1 2^25 4^2 10^2 40 28 1", "1 4^26 10 84 82 153"),
    ("1 2^152 4^26 10 84 82 1", "1 4^153 10 38 28^23 82 98"),
    ("1 2^97 4^153 10 38 28^23 82 1", "1 4^98 10^78 38 28^73 82 528 730^4 2200 23570 19684^2 16031"),
    ("1 2^16030 4^98 10^78 38 28^73 82 528 730^4 2200 23570 19684^2 1",
     "1 4^16031 10^98 28^78 112 82^73 244 1582 2188^4 187648 34287"),
    ("1 2^34286 4^16031 10^98 28^78 112 82^73 244 1582 2188^4 187648 1",
     "1 4^34287 10^16031 28^98 82^78 334 244^73 730 4744 6562^4 273332"),
    ("1 2^273331 4^34287 10^16031 28^98 82^78 334 244^73 730 4744 6562^4 1",
     "1 4^273332 10^34287 28^11609 86 82^4420 244^98 730^78 2998 2188^13 5632 6562^2 10230 19684^20 78718 "
     "59050^6 233718 177148^4 520606 531442 718102 1594324 2164912 4782970 8076215"),
]


def check():
    runs = parse("1 4 3")
    ok = True
    for i, (a, b) in enumerate(RECORDED, 1):
        if i > 1:
            runs, _ = simple(runs)
            same = show(runs) == a
            ok &= same
            print(f"reset {i}: start {'matches' if same else 'DIFFERS'}")
        r, ph, ev = reset_runs(parse(a)[1:-1])
        same = show(r) == b
        ok &= same
        print(f"reset {i}: {'matches' if same else 'DIFFERS'} ({ph} phases)")
        runs = r
    print("all match" if ok else "MISMATCH")
    return ok


def chain(seconds):
    runs = parse("1 4 3")
    first, cnt = {}, collections.Counter()
    t0 = time.time()
    i = 1
    while time.time() - t0 < seconds:
        i += 1
        runs, _ = simple(runs)
        try:
            r, ph, ev = reset_runs(runs[1:-1])
        except Odd as e:
            print(f"reset {i}: untested case {e.args[0][0]}")
            break
        kinds = {e[0] for e in ev}
        for k in kinds:
            first.setdefault(k, i)
        for e in ev:
            cnt[e[0]] += 1
        if kinds & UNTESTED:
            print(f"reset {i}: untested case {kinds & UNTESTED}")
            break
        runs = r
        if i % 250 == 0:
            print(f"reset {i}: {len(runs)} runs, largest digit has {max(len(str(d)) for d, k in runs)} decimal digits",
                  flush=True)
    print(f"followed resets 2..{i} in {time.time() - t0:.0f} s; last list has {len(runs)} runs, largest digit "
          f"{max(len(str(d)) for d, k in runs)} decimal digits")
    for k in first:
        print(f"  {k}: first at reset {first[k]}, {cnt[k]} times")


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'chain':
        chain(float(sys.argv[2]) if len(sys.argv) > 2 else 60)
    else:
        sys.exit(0 if check() else 1)
