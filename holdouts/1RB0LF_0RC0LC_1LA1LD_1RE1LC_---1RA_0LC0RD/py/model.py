"""Wall model of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD.

At a record (head in B at the right end) the tape is
    Lam  w^{n_K} W_{s_K} w^{n_{K-1}} ... W_{s_1} w^{n_0}  010111 B> 0^inf ,      w = 0101111,
with each wall W_s one of ten literals (a digit s in Z/10).  One pass (record to record) = the head goes left,
transmitting through the walls in states 0, 3, 5 and reflecting at the first wall in another state; every wall
it reaches advances s -> s+1 (mod 10).  Run counts change by small constants (tables below).
"""
WALLS = ["01011", "01111", "0101101", "11", "01", "1111", "0101", "011111", "1", "011"]
W = "0101111"
TAIL = "010111"
KIND = "TRRTRTRRRR"
NEED = [0, 1, 0, 1, 0, 1, 0, 0, 1, 1]
DLEFT = [None, -1, 1, None, 0, None, 0, 0, -1, -1]   # R events: change of the left run
DOUT = [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]                # blocks the event (R) / the X crossing (T) puts right of the wall
XLIT = {0: "01110", 3: "011111110", 5: "01111111110"}
# step counts (from bbtools.symtm runs, see py/rules.py): R event constant; T event 7*a + c; X crossing constant
STEPS_R = {1: 32, 2: 18, 4: 18, 6: 18, 7: 30, 8: 30, 9: 26}
STEPS_T = {0: 5, 3: 9, 5: 11}
STEPS_X = {0: 22, 3: 30, 5: 34}


class Irregular(Exception):
    pass


LAM_R = {"1101": ("111111", 0, 18), "111101111": ("1101", 1, 32)}   # left end reflecting: new, d, steps


def pass_(lam, n, s):
    """n[0..K] run counts (n[0] rightmost), s[1..K] wall states (s[0] unused). Mutates n, s; returns
    (steps, depth, new lam)."""
    K = len(s) - 1
    steps = 10 + 7 * n[0]             # right end, then cross run 0 leftwards
    r = [None] * (K + 2)
    r[1] = n[0] + 1
    k = 1
    while True:
        if k > K:
            if lam not in LAM_R:
                raise Irregular("left end")
            lam, d, c = LAM_R[lam]
            n[k - 1] = r[k] - 1 + d
            steps += c + 13 * (r[k] - 1)
            break
        st = s[k]
        if n[k] < NEED[st] + (1 if KIND[st] == "T" else 0):
            raise Irregular(f"short run {k}")
        if KIND[st] == "R":
            n[k] += DLEFT[st]
            n[k - 1] = r[k] - 1 + DOUT[st]
            steps += STEPS_R[st] + 13 * (r[k] - 1)
            s[k] = (st + 1) % 10
            break
        a = n[k] - NEED[st]
        steps += 7 * a + STEPS_T[st]
        r[k + 1] = a
        k += 1
    depth = k
    for j in range(k - 1, 0, -1):
        st = s[j]
        n[j] += 1
        n[j - 1] = DOUT[st] + r[j] - 1
        steps += STEPS_X[st] + 13 * (r[j] - 1)
        s[j] = (st + 1) % 10
    return steps, depth, lam


def tape(lam, n, s):
    out = [lam]
    K = len(s) - 1
    for k in range(K, 0, -1):
        out.append(W * n[k]); out.append(WALLS[s[k]])
    out.append(W * n[0]); out.append(TAIL)
    return "".join(out)


def parse(t):
    """Parse a record tape string (cells left of the head) into (lam, n, s) or None."""
    assert t.endswith(TAIL)
    body = t[:-6]
    # strip trailing runs/walls from the right
    n = []; s = [None]
    i = len(body)
    while True:
        c = 0
        while body[:i].endswith(W):
            i -= 7; c += 1
        n.append(c)
        # wall
        found = None
        for idx, lit in sorted(enumerate(WALLS), key=lambda x: -len(x[1])):
            if body[:i].endswith(lit) and body[:i - len(lit)].endswith(W * 2):
                found = idx; break
        if found is None:
            break
        i -= len(WALLS[found]); s.append(found)
    lam = body[:i]
    K = len(s) - 1
    s2 = [None] + s[1:]
    return lam, n, s2


# ---------------------------------------------------------------- general passes (exact, via bbtools.symtm)
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools import symtm as _sy  # noqa: E402
from bbtools.machine import Machine as _Machine  # noqa: E402
_M = _Machine.parse("1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD")
_ROT = {tuple(int(x) for x in (W[i:] + W[:i])): i for i in range(7)}
WIDX = {lit: i for i, lit in enumerate(WALLS)}


class State:
    """lam w^{n[K]} lit[K] ... lit[1] w^{n[0]} tail B> 0^inf ; lit[k] a wall literal (string)."""
    def __init__(self, lam, n, lit, tail=TAIL):
        self.lam, self.n, self.lit, self.tail = lam, n, lit, tail

    def string(self):
        out = [self.lam]
        for k in range(len(self.lit) - 1, 0, -1):
            out += [W * self.n[k], self.lit[k]]
        out += [W * self.n[0], self.tail]
        return "".join(out)

    def __repr__(self):
        parts = [f"<{self.lam}>"]
        for k in range(len(self.lit) - 1, 0, -1):
            parts += [str(self.n[k]), self.lit[k] if self.lit[k] not in WIDX else f"s{WIDX[self.lit[k]]}"]
        parts += [str(self.n[0]), f"<{self.tail}>"]
        return " ".join(parts)


def _to_items(tokens):
    """symtm tokens (no contexts) -> list of ('w', n) and ('l', str), merged and normalised."""
    items = []
    for t in tokens:
        if isinstance(t, int):
            items.append(("l", str(t)))
        elif isinstance(t, _sy.Rep):
            n = t.n.k
            assert t.n.is_const()
            if n == 0:
                continue
            if t.word in _ROT:
                i = _ROT[t.word]          # word = W[i:] + W[:i]  ->  W[i:] (W)^(n-1) W[:i]
                if i == 0:
                    items.append(("w", n))
                else:
                    items += [("l", W[i:]), ("w", n - 1), ("l", W[:i])]
            else:
                items.append(("l", "".join(map(str, t.word)) * n))
        elif isinstance(t, _sy.Blank):
            pass
        else:
            raise ValueError(t)
    # merge, and pull whole words out of literals
    out = []
    for kind, v in items:
        if kind == "l":
            if out and out[-1][0] == "l":
                out[-1] = ("l", out[-1][1] + v)
            else:
                out.append(("l", v))
        else:
            if v == 0:
                continue
            if out and out[-1][0] == "w":
                out[-1] = ("w", out[-1][1] + v)
            else:
                out.append(("w", v))
    return out


def _from_items(items, minrun=2):
    """Re-segment: literals are split around maximal stretches of >= minrun whole words; runs adjacent merged."""
    s_items = []
    for kind, v in items:
        if kind == "w":
            s_items.append(("w", v)); continue
        # explode a literal into runs of W (>= minrun) and leftovers, greedily from the left
        i = 0; buf = ""
        while i < len(v):
            j = v.find(W, i)
            if j < 0:
                buf += v[i:]; break
            k = j
            while v.startswith(W, k):
                k += 7
            if (k - j) // 7 >= minrun:
                buf += v[i:j]
                if buf:
                    s_items.append(("l", buf)); buf = ""
                s_items.append(("w", (k - j) // 7)); i = k
            else:
                buf += v[i:j + 1]; i = j + 1
        if buf:
            s_items.append(("l", buf))
    out = []
    for kind, v in s_items:
        if out and out[-1][0] == kind:
            out[-1] = (kind, out[-1][1] + v)
        else:
            out.append((kind, v))
    # whole words at the ends of a literal go to the neighbouring runs
    for i, (kind, v) in enumerate(out):
        if kind != "l":
            continue
        if i > 0 and out[i - 1][0] == "w":
            while v.startswith(W):
                v = v[7:]; out[i - 1] = ("w", out[i - 1][1] + 1)
        if i + 1 < len(out) and out[i + 1][0] == "w":
            while v.endswith(W):
                v = v[:-7]; out[i + 1] = ("w", out[i + 1][1] + 1)
        out[i] = ("l", v)
    res = []
    for kind, v in out:
        if kind == "l" and v == "":
            continue
        if res and res[-1][0] == kind:
            res[-1] = (kind, res[-1][1] + v)
        else:
            res.append((kind, v))
    return res


def _state_from_items(items):
    """items of the cells left of the head (head in B on blank) -> State."""
    # a literal next to a run may hold whole words at its ends that belong to the run (prefer runs); fine as is.
    lam = ""
    if items and items[0][0] == "l":
        lam = items[0][1]; items = items[1:]
    tail = ""
    if items and items[-1][0] == "l":
        tail = items[-1][1]; items = items[:-1]
    # now items alternate w, l, w, ..., w
    n = []; lit = [None]
    ws = [v for k, v in items if k == "w"]
    ls = [v for k, v in items if k == "l"]
    if not ws:
        return State(lam, [0], [None], tail)
    n = list(reversed(ws))
    lit = [None] + list(reversed(ls))
    # standard tail: if tail does not end the standard way, keep it
    return State(lam, n, lit, tail)


def from_string(t):
    return _state_from_items(_from_items([("l", t)]))


def to_config(st):
    toks = [_sy.Blank()]
    toks += [int(ch) for ch in st.lam]
    for k in range(len(st.lit) - 1, 0, -1):
        if st.n[k]:
            toks.append(_sy.Rep(tuple(int(x) for x in W), _sy.lin(st.n[k])))
        toks += [int(ch) for ch in st.lit[k]]
    if st.n[0]:
        toks.append(_sy.Rep(tuple(int(x) for x in W), _sy.lin(st.n[0])))
    toks += [int(ch) for ch in st.tail]
    return _sy.Config(toks, 1, [_sy.Blank()])


def generic_pass(st):
    stop = lambda c: c.steps.k > 1 and c.state == 1 and isinstance(c.right[0], _sy.Blank)
    try:
        c = to_config(st)
        _sy.run(_M, c, stop, max_moves=30000)
    except RuntimeError:
        c = to_config(st)      # a run in a phase the plain crossing does not see: re-bracket repeats (slower)
        _sy.run(_M, c, stop, max_moves=10 ** 6, rotate=True)
    return _state_from_items(_from_items(_to_items(c.left))), c.steps.k


def fast_pass(st):
    """The rule tables, when they apply; else None."""
    if st.tail != TAIL or st.lit[0] is not None:
        return None
    K = len(st.lit) - 1
    # walk the walls the pass would visit, checking they are standard and long enough
    k = 1
    while True:
        if k > K:
            if st.lam not in LAM_R:
                return None
            break
        L = st.lit[k]
        if L not in WIDX:
            return None
        sk = WIDX[L]
        if st.n[k] < NEED[sk] + (1 if KIND[sk] == "T" else 0) + 1:
            return None
        if KIND[sk] == "R":
            break
        k += 1
    s = [None] + [WIDX.get(x) for x in st.lit[1:]]
    n = list(st.n)
    steps, depth, lam = pass_(st.lam, n, s)
    lit = [None] + [WALLS[x] if x is not None else st.lit[i + 1] for i, x in enumerate(s[1:])]
    return State(lam, n, lit, TAIL), steps


def step_pass(st):
    r = fast_pass(st)
    if r is not None:
        return r[0], r[1], True
    s2, k = generic_pass(st)
    return s2, k, False


# ---------------------------------------------------------------- memoised symbolic passes
_MEMO = {}
MEMO_MIN = 6
_WT = tuple(int(x) for x in W)


def _cnt(st, k, m):
    return _sy.lin(st.n[k]) if st.n[k] < m else _sy.lin(f"v{k}") + m


def _sym_config(st, m, j):
    """walls 1..j and their runs symbolic (v_k + m; a count below m stays a constant), the rest of the tape a
    context L (or the left end if j > K)."""
    K = len(st.lit) - 1
    if j > K:
        toks = [_sy.Blank()] + [int(ch) for ch in st.lam]
        j = K
    else:
        toks = [_sy.Ctx("L")]
    toks.append(_sy.Rep(_WT, _cnt(st, j, m)))
    for k in range(j, 0, -1):
        toks += [int(ch) for ch in st.lit[k]]
        toks.append(_sy.Rep(_WT, _cnt(st, k - 1, m)))
    toks += [int(ch) for ch in st.tail]
    return _sy.Config(toks, 1, [_sy.Blank()])


def _sym_run(st, j):
    stop = lambda c: c.steps.k > 1 and c.state == 1 and isinstance(c.right[0], _sy.Blank)
    for rot in (False, True):
        c = _sym_config(st, MEMO_MIN, j)
        try:
            _sy.run(_M, c, stop, max_moves=30000, rotate=rot)
            return ("ok", c.left, c.steps)
        except _sy.TouchContext:
            return ("deeper",)
        except Exception:
            continue
    return ("fail",)


def memo_pass(st):
    """A pass run once symbolically for the shape of the walls it reaches (wall words, tail, left end if reached;
    counts v_k + MEMO_MIN) and reused for every state of that shape with counts >= MEMO_MIN.  Exact: the symbolic run
    holds for every value of the variables and never looks at the context.  Returns (state, steps) or None."""
    K = len(st.lit) - 1
    for j in range(1, K + 2):
        small = tuple(x if x < MEMO_MIN else None for x in st.n[:min(j, K) + 1])
        key = (tuple(st.lit[1:j + 1]), st.tail, st.lam if j > K else None, small)
        if key not in _MEMO:
            _MEMO[key] = _sym_run(st, j)
        res = _MEMO[key]
        if res[0] == "deeper":
            continue
        if res[0] == "fail":
            return None
        _, left, steps = res
        jj = min(j, K)
        env = {f"v{k}": st.n[k] - MEMO_MIN for k in range(jj + 1) if st.n[k] >= MEMO_MIN}
        items = []
        if j <= K:
            items.append(("l", st.lam))
            for k in range(K, j, -1):
                items += [("w", st.n[k]), ("l", st.lit[k])]
        toks = []
        for t in left:
            if isinstance(t, _sy.Ctx):
                continue
            if isinstance(t, _sy.Rep):
                toks.append(_sy.Rep(t.word, _sy.lin(t.n.subs(env))))
            else:
                toks.append(t)
        items += _to_items(toks)
        return _state_from_items(_from_items(items)), steps.subs(env)
    return None
