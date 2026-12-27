"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the unit chain (unit_chain.py) against the sweep rule proved in Lean.

unit_rule.py is the rule of lean/SweepRule.lean on unit lists.  This script runs it with linear-time sweeps and
compares the chain with it in two ways:

    python3 chain_vs_rule.py run ROUNDS      from the run (the 21st pure list after step 20,000), every round of a
                                             free-running chain against the rule at each list with only boundaries
    python3 chain_vs_rule.py random N SEED   N random lists (long unit x, units of 3 to 24 that are 0 or 2 mod 3); where
                                             the chain has a case, one chain round against the rule run to the next
                                             list with only boundaries (all units but the two oldest compared)
"""
import sys, time, random
import unit_rule as UR
import sweep_rule as S
from unit_chain import Chain, snapshots
sys.setrecursionlimit(1000000)
G, K, LEFT = UR.G, UR.K, UR.LEFT
def nxt(z,u,us,j):
    # UR.nxt(z, u, us[j:]) without copying the list
    r=u%3; n=len(us)-j
    def P(u,lim):
        if n>=2 and us[j]%3==0 and us[j]>=3: return 'P6'
        return 'P3' if u>=lim else None
    if z=='P3' and r==2: return P(u,2)
    if z=='P6' and r==0 and u>=3: return 'Q'
    if z in ('Q','R') and r==2: return 'R'
    if z in 'QR' and r==0 and u>=3: return P(u,3)
    if z=='F' and r==0 and u>=3: return 'R'
    if z=='S' and r==0 and u>=3: return 'R'
    if z in 'ST' and r==1 and u>=4: return P(u,4)
    if z=='E' and r==2: return 'F'
# unit_rule.back and unit_rule.sweep without the quadratic list copies (same answers on 170,000 random lists)
def back(z,us,m,g,acc):
    pre=[]; j=0
    while len(us)-j>1:
        u=us[j]; j+=1
        z2=nxt(z,u,us,j)
        if z2 is None or u+g<G[z2]: return None
        pre.append((m,u+g-G[z2])); z,m,g=z2,K[z2],G[z2]
    pre.reverse()
    u=us[j]; e=LEFT.get((z,u%3))
    if e is None or u<3: return None
    if e: return [(m,u+e+g)]+pre+acc
    return [('I',5),(m,u-3+g)]+pre+acc if u>=4 or z in 'QR' else None

P=UR.P; sub2=UR.sub2
def sweep(its):
    i=next(k for k,(m,_) in enumerate(its) if m!='I')
    acc=[u for _,u in its[i-1::-1]] if i else []
    m,u=its[i]; r=its[i+1:]
    if m=='S':
        r=sub2(r)
        if r is None: return None
        return back('S',[u]+acc,'I',2,r) if u else (back('R',acc,'T',1,r) if acc else None)
    if m=='T':
        if not r: return None
        if u==1 and acc:
            if P(9,acc,0)=='P6': return back('P6',acc,'I',3,r)
            return back('P3',acc,'S',1,[(r[0][0],r[0][1]+2)]+r[1:])
        return back('T',[u]+acc,r[0][0],r[0][1]+2,r[1:])
    return back('E',[u]+acc,'E',2,[]) if not r else None



def pure(it):
    return all(m == 'I' for m, _ in it[:-1])


def run(n, every):
    snap = list(snapshots(700))
    it = UR.conv(*next((lo, a) for k, lo, a in S.machine(10 ** 6) if k > 20000))
    c, rounds, sweeps, t0 = None, 0, 0, time.time()
    while True:
        if pure(it):
            units = [u for _, u in it][::-1][1:-1]       # right to left, without the end unit and the left-end unit
            if c is None and units == snap[20][0]:
                c = Chain(units, '9')
            elif c is not None:
                c.round()
                rounds += 1
                if c.units() != units:
                    print('chain and rule differ at round', rounds)
                    return
                if rounds % every == 0:
                    print(f'{rounds} rounds, {sweeps} sweeps, {len(units)} units, x = {units[0]}, {time.time() - t0:.0f} s', flush=True)
                if rounds == n:
                    print(f'chain and rule agree on all {n} rounds ({sweeps} sweeps)')
                    return
        it = sweep(it)
        sweeps += c is not None
        assert it is not None


def rand(n, seed):
    random.seed(seed)
    st = dict(agree=0, differ=0, chain_has_no_case=0, too_short=0, rule_has_no_case=0)
    for _ in range(n):
        mid = [random.choice([3 * random.randint(1, 8), 3 * random.randint(0, 7) + 2]) for _ in range(random.randint(3, 30))]
        x, left = 3 * random.randint(3, 60), random.randint(3, 30)
        it = [('I', left)] + [('I', u) for u in mid[::-1]] + [('I', x), ('E', 14)]
        c = Chain([x] + mid, None)
        try:
            c.round()
        except (ValueError, AssertionError, AttributeError):
            st['chain_has_no_case'] += 1
            continue
        w = c.units()
        for _ in range(2000):
            it = sweep(it)
            if it is None or pure(it):
                break
        if it is None:
            st['rule_has_no_case'] += 1
            continue
        v = [u for _, u in it][::-1][1:-1]
        k = min(len(v), len(w)) - 2
        if k <= 0:
            st['too_short'] += 1
        else:
            st['agree' if v[:k] == w[:k] else 'differ'] += 1
    print(st)


if __name__ == '__main__':
    if sys.argv[1] == 'run':
        run(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1000)
    else:
        rand(int(sys.argv[2]), int(sys.argv[3]))
