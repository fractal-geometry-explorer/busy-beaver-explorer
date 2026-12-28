"""The even part of the two-stack form as a normal form, and how much a lazy evaluation of it costs.

Halve the numbers of an even configuration.  One R1 with everything its frame does is then a map P on stacks (nonnegative
numbers, zeros below the bottom; the top is written last):

    P(L, a, b) = P^b(L, 0), a + 1

P adds 1 to the sum.  The result always ends in a number of at least 1, so P can be undone: from (M, a + 1), undo P on M until
the top is 0 for the first time.  With Z = "push 0", every stack is therefore P^k Z P^j Z ... in exactly one way, and in this
form a power of P costs nothing.  Only reading off the numbers costs something:

    top(P^k S) = 1 + top(rest(P^(k-1) S)),     rest(P^k S) = P^b Z rest(rest(Q)),   Q = P^(k-1) S, b = top(Q)

usage: python3 py/normalform.py SEED K [KMAX]   a random stack S of 24 numbers: for k <= KMAX the top of P^k S, and how many tops had to
                                           be worked out for it (each distinct stack once), against the number of P in
                                           the direct run (for k <= K, where both are compared)
"""
import random
import sys
import threading

ids, nodes, TOP, REST = {}, [], {}, {}


def mk(*t):
    """The node of ("zero",), ("lit", value, rest), ("p", k, B) = P^k Z B or ("q", k, S) = P^k S."""
    if t not in ids:
        ids[t] = len(nodes)
        nodes.append(t)
    return ids[t]


ZERO = mk("zero")


def power(S, k):
    t = nodes[S]
    if k == 0:
        return S
    if t[0] in "pq":
        return mk(t[0], t[1] + k, t[2])
    return mk("q", k, S)


def before(S):
    t = nodes[S]
    return mk("p", t[1] - 1, t[2]) if t[0] == "p" else power(t[2], t[1] - 1)


def top(S):
    if S not in TOP:
        t = nodes[S]
        TOP[S] = (0 if t[0] == "zero" or t[:2] == ("p", 0) else t[1] if t[0] == "lit" else 1 + top(rest(before(S))))
    return TOP[S]


def rest(S):
    if S not in REST:
        t = nodes[S]
        if t[0] == "zero":
            r = ZERO
        elif t[0] == "lit" or t[:2] == ("p", 0):
            r = t[2]
        else:
            Q = before(S)
            r = mk("p", top(Q), rest(rest(Q)))
        REST[S] = r
    return REST[S]


def direct(L, k):
    """P^k on the list L (top last): the list and the number of P done, nested ones included."""
    L, n = list(L), 0

    def P():
        nonlocal n
        n += 1
        L[:0] = [0] * (2 - len(L))
        b, a = L.pop(), L.pop()
        L.append(0)
        for _ in range(b):
            P()
        L.append(a + 1)

    for _ in range(k):
        P()
    return L, n


def main(seed, K, kmax):
    random.seed(seed)
    L = [int(random.expovariate(0.45)) for _ in range(24)]
    S = ZERO
    for v in L:
        S = mk("lit", v, S)
    print("S =", L)
    for k in range(1, kmax + 1):
        a, more = top(power(S, k)), ""
        if k <= K:
            D, n = direct(L, k)
            assert D[-1] == a
            more = f"direct run {n}"
        print(f"k {k} top {a} tops worked out {len(TOP)} {more}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    sys.setrecursionlimit(10**6)
    threading.stack_size(512 << 20)
    a = [int(x) for x in sys.argv[1:]]
    t = threading.Thread(target=main, args=(a[0], a[1], a[2] if len(a) > 2 else a[1]))
    t.start()
    t.join()
