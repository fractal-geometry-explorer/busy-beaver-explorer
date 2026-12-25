"""The twins 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- and 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---, with jumps.

The rules are DeepMind's (OdometerReduction files of the two machines); the jump over many visits is ours. State: mode, stack
(top last), word (next cell last; blank after its end). In mode R the head reads the word and pushes tokens. Reading 0 or 11
sends it into the stack once, a visit. Tokens: 0 and 1 are a binary digit, 3 turns into 2 at its first visit.

Unlike in odometer.py, token 2 does not divide by 3. One visit to a 2 depends on what is below it:
  0 2^m   stays as it is and passes K(m) visits on: K(1) = 2 and, for m > 1, K(m) = 3 K(m-1) + 1 + K(1) + ... + K(m-2),
          so 2, 7, 24, 82, ...
  1 2^m   ends with a 0 on top and the 2s moved below it; this is done rule by rule.
So a stack is a row of binary counters and multipliers, and any number of visits is one pass over it with big numbers. A visit
that runs off the left end (the stack is used up) is done rule by rule. Every step count is exact.
The rules and the jump are proved in tools/lean/TM/Multiplier.lean.
"""

W = ["0010", "1010", "110", "010"]          # the tokens on the tape, read from the head outwards
TWIN_D = "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"
TWIN_F = "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"
VISITS, STEPS = [None, 2], [None, 63]       # of a block 0 2^m: visits passed on, and its own machine steps


def block(m):
    while len(VISITS) <= m:
        j = len(VISITS)
        k, c = [1] + VISITS[1:], [12] + STEPS[1:]
        VISITS.append(sum(k[:j - 1]) + 3 * k[j - 1])
        STEPS.append(3 * j + 9 + sum(12 + x for x in c[:j - 1]) + 24 + 3 * c[j - 1])
    return VISITS[m], STEPS[m]


def visits(st, n):
    """makes up to n visits to the stack -> (visits made, machine steps); stops before one that runs off the left end"""
    done = cost = 0
    while done < n and st:
        t, r = st[-1], n - done
        if t == 3:
            st[-1] = 2
            done, cost = done + 1, cost + 3
        elif t < 2:                         # a binary number: v visits stay in it, each 2^a more take one below
            i, v, j = len(st), 0, 0
            while i and st[i - 1] < 2:
                i -= 1
            for x in st[i:]:
                v = 2 * v + 1 - x
            a = len(st) - i
            if r > v:
                low = st[:i]
                j, c = visits(low, -((v - r) >> a))
                st[:i] = low
                cost += c
                r = min(r, v + (j << a))
            v, k = v + (j << a) - r, r
            for x in range(len(st) - 1, len(st) - 1 - a, -1):
                o = (k + st[x]) >> 1        # visits this digit passes on
                cost += 12 * o + 3 * (k - o)
                st[x], k, v = 1 - (v & 1), o, v >> 1
            if not r:
                break
            done += r
        else:
            m = 0
            while m < len(st) and st[-1 - m] == 2:
                m += 1
            if m == len(st):
                break
            if st[-1 - m] == 0:
                K, C = block(m)
                low = st[:-1 - m]
                j, c = visits(low, r * K)
                d = j // K
                if j % K:                   # the last block visit cannot be finished: leave it out
                    low = st[:-1 - m]
                    c = visits(low, d * K)[1]
                st[:] = low + [0] + [2] * m
                done, cost = done + d, cost + c + d * C
                if d < r:
                    break
            else:
                s = list(st)
                c = one_visit(s, [], True)
                if c is None:
                    break
                st[:] = s
                done, cost = done + 1, cost + c
    return done, cost


def put(w, s):
    w.extend(int(x) for x in reversed(s))


def one_visit(st, w, attempt):
    """One visit rule by rule, the visits inside it by visits() -> machine steps. If it runs off the left end: None when it
    is an attempt; otherwise st and w are left as they are when the head is back in mode R there."""
    base, cost = len(w), 0
    put(w, "10")
    while True:                             # the head on the stack's top token, coming from the right
        if not st:
            return None if attempt else cost + 7
        t = st.pop()
        if t == 2:
            put(w, "000")
            cost += 3
        elif t == 1 and w[-1]:
            del w[-2:]
            put(w, "101010")
            cost += 8
        else:
            break
    if t == 1:
        w.pop()
        put(w, "000")
        cost += 3
    elif t == 3 and not w[-1] and w[-2]:
        del w[-2:]
        put(w, "101")
        cost += 2
    else:
        assert w[-1] or not w[-2]
        cost += 3 if w[-1] else 9
        del w[-2:]
        st.append(1 if t == 0 else 2)
    while len(w) > base:                    # mode R on the cells this visit has written
        two = len(w) - base > 1 and w[-2]
        if not w[-1] or two:
            if not w[-1]:
                w[-1] = 1
                cost += 5
            else:
                w[-1] = w[-2] = 0
                cost += 7
            d, c = visits(st, 1)
            cost += c
            if not d:
                return None if attempt else cost + one_visit(st, w, False)
        elif not w[-3]:
            del w[-3:]
            st.append(2)
            cost += 7
        else:
            assert not w[-4]
            del w[-4:]
            st.append(0)
            cost += 4
    return cost


class Multiplier:
    def __init__(self, m):
        self.m, self.start = m, ["R", [0], [1, 0, 1, 0]]        # at step 47
        self.near = 0                                           # times the word began 1011: one or two cells from a halt

    def small(self, s):
        return True

    def step(self, s):
        """changes s; -> exact number of machine steps, or 0 if the machine halts"""
        mode, st, w = s
        if len(w) < 5:
            w[:0] = [0] * (8 - len(w))
        if mode == "A":                     # twin D only: a 0 token was pushed on 1011, the head is on the last 1
            if w[-1]:
                return 0
            if not w[-2]:
                s[0] = "R"
                return 2
            if not w[-3]:
                s[0] = "R"
            del w[-3:]
            st.append(3)
            return 3
        if not w[-1] or w[-2]:
            if w[-1]:
                w[-1] = w[-2] = 0
                c = 7
            else:
                w[-1] = 1
                c = 5
            d, k = visits(st, 1)
            return c + (k if d else one_visit(st, w, False))
        if not w[-3]:
            del w[-3:]
            st.append(2)
            return 7
        if not w[-4]:
            del w[-4:]
            st.append(0)
            return 4
        self.near += 1
        if self.m == TWIN_D:
            del w[-4:]
            st.append(0)
            s[0] = "A"
            return 4
        if w[-5]:
            return 0
        del w[-5:]
        w.append(0)
        st.append(1)
        return 12

    def tape(self, s):
        mode, st, w = s
        word = "".join(map(str, reversed(w))) or "0"
        return "%d 10%s1|%s|%s" % (1 if mode == "R" else 3, "".join(W[t] for t in reversed(st)), word[0], word[1:])

    def random(self, rnd):
        """a random state whose next step is short enough for a direct run"""
        while True:
            d = self.m == TWIN_D
            st = [rnd.randrange(4 if d else 3) for _ in range(rnd.randint(0, 9))]
            s = [rnd.choice("RRA") if d else "R", st, [rnd.randrange(2) for _ in range(rnd.randint(0, 8))]]
            if self.step([s[0], list(st), list(s[2])]) < 10 ** 6:
                return s


MACHINES = [TWIN_D, TWIN_F]
