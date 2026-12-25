"""An odometer: a stack of tokens on one side, a word of 0s and 1s on the other. The map in DeepMind's proof.

State: mode, stack (top last), word (next cell last; blank after its end).
  R: the head reads the word and pushes tokens.          A, F, P: the same with other rules, on some of the machines.
  L: the head walks into the stack and subtracts one.
Tokens 0 and 1 are a binary digit (0 has one to give, 1 has not), token 2 divides by K. Subtracting n from
the stack is done digit by digit here, where the machine makes n separate visits. That is what makes the map fast.
"""


class Odometer:
    never_top = None                                # a token that is never on top of the stack in mode R

    def __init__(self, K, rules, special, words, end, sides):
        """rules[mode] = {word read: (new mode, token pushed or None, word written) or None for a halt};
        special[token] = (new mode, token written or None, word written) for a visit from the right; tokens > 2 only.
        A tuple pushes several tokens, the top one last. sides[mode] = (state, cells between stack and word)"""
        self.K, self.words, self.end, self.sides = K, words, end, sides
        many = lambda t: () if t is None else t if isinstance(t, tuple) else (t,)  # noqa: E731
        self.rules = {q: {tuple(map(int, k[::-1])): v and (v[0], many(v[1]), [int(c) for c in v[2][::-1]])
                          for k, v in r.items()} for q, r in rules.items()}
        self.lens = {q: sorted({len(k) for k in r}) for q, r in self.rules.items()}
        self.special = {t: (v[0], many(v[1]), [int(c) for c in v[2][::-1]]) for t, v in special.items()}
        self.two = [0, 1, 0] if K == 3 else [0, 0, 0]
        # what a drained token 2 leaves behind, by the remainder of what is below it, next cell last
        self.rest = [[0, 1, 0], [0, 1, 1], [0, 0, 1]] if K == 3 else [[0, 0, 0], [0, 0, 1]]

    def subtract(self, st):
        """one visit -> (number of visits to the deepest token reached, or 0 if the stack has nothing to give,
        or -1 if a token > 2 is in the way)"""
        n, i, best, old = 1, len(st) - 1, 1, []
        while n:
            if i < 0:
                best = 0
                break
            t = st[i]
            if t == 2:
                n *= self.K
            elif t > 2:
                best = -1
                break
            else:
                b = 1 - t
                old.append((i, t))
                st[i] = 1 - ((b - n) & 1)
                n = (n - b + 1) >> 1
            if n > best:
                best = n
            i -= 1
        if best <= 0:
            for i, t in old:
                st[i] = t
        return best

    def drain(self, st):
        """the stack has nothing to give: it all comes off, deepest token nearest to the head"""
        out, c = [], 0
        for t in st:
            if t == 2:
                out.append(self.rest[c % self.K])
                c //= self.K
            else:
                out.append([0, 1, 0, 1])
                c = 2 * c + 1 - t
        w = []
        for x in reversed(out):
            w += x
        return w + [0, 1]

    def step(self, s):
        """changes s; -> number of machine steps this surely takes, or 0 if the machine halts"""
        mode, st, w = s
        if mode == "L":
            n = self.subtract(st)
            if n > 0:
                s[0] = "R"
                return n
            if n == 0:
                w += self.drain(st)
                st.clear()
                s[0] = "R"
                return 1
            t = st.pop()
            if t == 0:
                s[0] = "R"
                st.append(1)
            elif t == 1:
                w += [0, 1, 0, 1]
            elif t == 2:
                w += self.two
            else:
                q, tok, word = self.special[t]
                s[0] = q
                st += tok
                w += word
            return 1
        r = self.rules[mode]
        for k in self.lens[mode]:
            if len(w) < k:
                w[:0] = [0] * (k + 8 - len(w))
            v = r.get(tuple(w[-k:]), 0)
            if v != 0:
                if v is None:
                    return 0
                del w[-k:]
                s[0] = v[0]
                st += v[1]
                w += v[2]
                return 1
        raise ValueError("no rule for %s %s" % (mode, w[-6:][::-1]))

    def tape(self, s):
        mode, st, w = s
        stack = "".join(self.words[t] for t in reversed(st)) + self.end
        word = "".join(map(str, reversed(w))) or "0"
        state, prefix = self.sides[mode]
        if mode == "L":                             # the head is on the stack's first cell
            a, h, b = stack[1:], stack[0], prefix + word
        else:
            a, h, b = prefix + stack, word[0], word[1:]
        return "%d %s|%s|%s" % ((state, b, h, a) if self.sides["right"] else (state, a, h, b))


R3 = {"0": ("L", None, "1"), "100": ("R", 2, ""), "11": ("L", None, "10"), "1010": ("R", 0, ""), "10111": None}
R2 = {"0": ("L", None, "1"), "100": ("R", 2, ""), "1010": ("R", 0, "")}
SHIELD_R = dict(R3, **{"10110": ("A", 0, "")})
SHIELD_A = {"1": ("L", None, "00"), "000": ("R", 3, ""), "010": ("R", 3, ""), "0010": ("R", 4, ""),
            "0110": ("A", 3, ""), "00110": ("A", 4, ""), "0111": None, "00111": None}
SHIELD_L = {3: ("L", None, "0010"), 4: ("R", 5, ""), 5: ("L", None, "01010")}
W = ["0010", "1010", "110"]
W6 = W + ["1110", "00110", "10110"]

# Three machines where the word 11 opens a second mode or a second kind of token. Here the token words start with the
# cell next to the head, so nothing stands between stack and word in modes R and L.
# Tokens 0, 1, 2 are made of two frames: 3 is the frame 10, 4 is one cell (2 = 4 3, 0 = 4 4 3, 1 = 3 3, top last).
# TWIN covers every tape. In the second machine a frame 4 on top is met in two ways, so only mode R has a tape.
TWIN = Odometer(2, {"R": dict(R2, **{"110": ("A", 2, ""), "1011": ("F", (4, 4, 4), ""), "111": None}),
                    "A": {"00": ("R", 3, ""), "10": ("A", 3, ""), "01": ("F", 4, ""), "11": None},
                    "F": {"0": ("R", 3, ""), "1": ("F", 4, "")},
                    "P": {"0": ("A", 3, ""), "1": ("L", None, "00")}},
                {3: ("L", None, "10"), 4: ("P", None, "")}, ["1000", "1010", "100", "10", "0"], "101",
                {"R": (0, ""), "L": (1, ""), "A": (4, ""), "F": (5, "0"), "P": (2, "0"), "right": True})
TWIN2 = Odometer(2, {}, {}, ["1011", "1010", "101", "10", "1"], "1011", {"R": (1, ""), "right": False})
TWIN2.rules, TWIN2.lens, TWIN2.special = TWIN.rules, TWIN.lens, TWIN.special
TWIN2.never_top = 4

MACHINES = {
    "1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF": (TWIN, [0, 0], "0101"),
    "1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---": (TWIN2, [0, 0], "0101"),
    # 7 and 8 stop at two 1s in a row after 10 or 1100: a longer run of 1s has no rule here
    "1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF": (
        Odometer(2, {"R": dict(R2, **{"1101": ("L", None, "1000"), "11000": ("R", (4, 3), ""), "110010": ("R", 5, ""),
                                      "111": None, "10110": ("R", 7, ""), "1100110": ("R", 8, "")})},
                 {3: ("L", None, "10"), 4: ("R", 2, ""), 5: ("R", 6, ""), 6: ("R", 2, "000"), 7: ("R", (2, 3), ""),
                  8: ("R", (4, 3, 3), "")},
                 ["1001", "1011", "101", "10", "100", "100100", "101100", "10001", "1000100"], "101",
                 {"R": (2, ""), "right": False}), [0, 0], "0101"),
    "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---": (
        Odometer(3, {"R": SHIELD_R, "A": SHIELD_A}, SHIELD_L, W6, "1",
                 {"R": (2, "10"), "L": (0, "10"), "A": (0, "110"), "right": False}), [0, 2, 0], ""),
    "1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA": (
        Odometer(3, {"R": SHIELD_R, "A": SHIELD_A}, SHIELD_L, W6, "1",
                 {"R": (3, "10"), "L": (1, "10"), "A": (1, "110"), "right": False}), [0, 0], ""),
    "1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB": (
        Odometer(3, {"R": dict(R3, **{"10110": ("L", None, "10101")})}, {}, W, "1",
                 {"R": (0, "010"), "L": (2, "010"), "right": True}), [0, 2, 0], ""),
    "1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---": (
        Odometer(2, {"R": dict(R2, **{"110": ("R", 2, ""), "1011": ("R", 2, "0"), "11101": ("L", 0, "0"),
                                      "11100": ("R", 3, ""), "1111": None}),
                     "A": {"0": ("R", 2, ""), "10": ("R", 0, ""), "11": ("L", 2, "1")}},
                 {3: ("R", 4, ""), 4: ("A", 2, "")}, W + ["00010", "10010"], "1",
                 {"R": (2, "0"), "L": (0, "0"), "A": (1, "110"), "right": False}), [0, 0], "0101"),
    "1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---": (
        Odometer(2, {"R": dict(R2, **{"110": ("R", 2, ""), "1011": ("L", None, "1000"), "111": None})}, {}, W, "1",
                 {"R": (2, "0"), "L": (0, "0"), "right": False}), [0, 0], "0101"),
    "1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---": (
        Odometer(2, {"R": dict(R2, **{"110": ("R", 2, ""), "1011": ("L", None, "0001"), "111": None})}, {}, W, "1",
                 {"R": (2, "0"), "L": (0, "0"), "right": False}), [0, 0], "0101"),
}


def start(m):
    mach, st, w = MACHINES[m]
    return mach, ["R", list(st), [int(c) for c in w[::-1]]]
