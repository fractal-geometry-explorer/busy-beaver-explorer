"""h(u) for the G recursion of 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB, memoized by odd part.
H(z)=3(z+1)/2 (z odd); H(z)=z-4+H(H(z/2)+1) (z even), H(6)=14, z=2^a halt, z=5*2^a loop.
Tower of u: T[u][j] = H(u*2^j). h(u) = first j where computing T[u][j] halts.
"""
import sys, threading, pickle, time
sys.setrecursionlimit(10**7)
class Halt(Exception): pass
class Loop(Exception): pass
class Fuel(Exception): pass
class Cyc(Exception): pass
T = {}      # u -> list of values (index j - base)
S = {}      # u -> ('H'|'L'|'C', level)
base = lambda u: 1 if u == 3 else 0
busy = {}   # u -> level being computed
fuel = [0]
def ext(u, a):
    """ensure T[u] covers level a; raise Halt/Loop if tower stops at level <= a"""
    st = S.get(u)
    if st and st[1] <= a:
        raise {'H': Halt, 'L': Loop, 'C': Cyc}[st[0]]
    t = T.get(u)
    if t is None:
        t = T[u] = [14] if u == 3 else [3 * (u + 1) >> 1]
    b = base(u)
    while b + len(t) - 1 < a:
        j = b + len(t)
        if u in busy:
            S[u] = ('C', busy[u]) if False else None  # placeholder
            raise Cyc
        busy[u] = j
        try:
            fuel[0] -= 1
            if fuel[0] < 0: raise Fuel
            w = H(t[-1] + 1)
        except Halt:
            S[u] = ('H', j); raise
        except Loop:
            S[u] = ('L', j); raise
        except Cyc:
            S[u] = ('C', j); raise
        finally:
            del busy[u]
        t.append((u << j) - 4 + w)
    return t[a - b]
def H(z):
    if z & 1: return 3 * (z + 1) >> 1
    a = (z & -z).bit_length() - 1; u = z >> a
    if u == 1: raise Halt
    if u == 5: raise Loop
    return ext(u, a)
def h(u, J, budget):
    fuel[0] = budget
    try:
        ext(u, J)
        return ('-', J)
    except Halt: return ('H', S[u][1])
    except Loop: return ('L', S[u][1])
    except Cyc: return ('C', S[u][1])
    except (Fuel, RecursionError):
        busy.clear()
        return ('?', base(u) + len(T[u]))
def main():
    N0 = int(sys.argv[1]); N = int(sys.argv[2]); J = int(sys.argv[3]); B = int(sys.argv[4])
    out = {}
    t0 = time.time()
    for u in range(N0 | 1, N, 2):
        if u == 5: continue
        out[u] = h(u, J, B)
        if len(T) > 3000000: T.clear(); S.clear()
    import os
    pickle.dump(out, open(f'/tmp/h_{N0}_{N}_{J}.pkl', 'wb'))
    os.system(f'cp /tmp/h_{N0}_{N}_{J}.pkl /mnt/project-files/g-hdepth/tab/')
    print(N0, N, time.time() - t0)
    from collections import Counter
    print(Counter(k for k, _ in out.values()))
    print(sorted(Counter(v for k, v in out.values() if k == 'H').items())[:60])
threading.stack_size(1 << 30)
th = threading.Thread(target=main); th.start(); th.join()
