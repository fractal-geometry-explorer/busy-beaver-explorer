"""Concrete check of the decomposition of a round into segments (exact run lengths).
Segment: starts at a run token r (the latest run with >= MARGIN separators between it and the cursor token, or the
shared last run of the previous segment); simulated as  50 | r ...  ; either it turns back (round ends) or the head
leaves it to the right in state A at a run's end (goes on): its change is then read with a stand-in turn after it."""
import sys, os
os.environ['K'] = str(10**9)
sys.argv = ['x']
import tr3
from tr3 import *
SEPT = ['w0', 1, 'w10']
MARGIN = int(os.environ.get('MARGIN', 0))

def sim(body, whole):
    r = rnd(conc(body, []), whole)
    return r

def decomp(T):
    """T: concrete token list with '$'.  Returns the new token list or 'HALT' or raises."""
    # hat part: the budget T[0] (a run) then the rest
    out = []; i = 1          # out: emitted new tokens (after the budget); i: next old token index
    bud = T[0]
    last = None              # index in T of the shared run (start of the pending segment), or None
    while True:
        # pass: find the next cursor token from i (H from a run boundary)
        seps, ci = h_scan(T[i:])
        ci += i
        # segment start: latest run j in [i-1 .. ci) with >= MARGIN separators between j+1 and ci
        js = [j for j in range(max(i - 1, 1) if last is None else i - 1, ci) if isrun(T[j]) and h_scan(T[j + 1:ci])[0] >= MARGIN
              and h_scan(T[j + 1:ci])[1] is None]
        if last is not None: js = [j for j in js if j >= last]
        if not js:
            return ('hat',)
        j = max(js)
        if last is not None and j > last:
            pass
        # emit the old tokens before j (unchanged), but if last is set, out already ends with T[last]'s new value
        if last is not None:
            if j > last:
                out += T[last + 1:j] if False else []
        out_keep = out
        # extend the segment until it is determined
        k = ci + 1
        while True:
            W = T[j:k]
            whole = W[-1] == '$'
            seg0 = [out[-1]] if (last is not None and j == last) else [T[j]]
            body = [50] + SEPT + seg0 + list(W[1:-1] if whole else W[1:])
            r = sim(body, whole)
            if r[0] == 'halt': return 'HALT'
            if r[0] == 'need' and r[1] == 'A' and isrun(W[-1]) and not whole:
                r2 = sim(body + ST, True)
                if r2[0] == 'ok' and r2[1][-len(ST):] == STR and r2[1][:4] == [49] + SEPT:
                    x = r2[1][4:-len(ST)]
                    break
            if r[0] == 'need':
                k += 1; continue
            x = r[1]
            assert x[:4] == [49] + SEPT, ('reach', body, x)
            x = x[4:]
            if whole or x[-2:] == list(W[-2:]):
                # round ends
                if last is not None and j == last: out = out[:-1]
                else: out = out + T[(last + 1 if last is not None else 1) if False else 0:0]
                return ('end', j, x, k, whole)
            k += 1
        # goes on: x is the new segment; the last token of x is a run shared with the next segment
        yield_ = (j, x, k)
        return ('on', j, x, k)

def full_round(T):
    """Apply segments repeatedly."""
    new = []; i = 1; last = None; res = []
    cur = list(T)
    pos = 1; outp = [None]   # output tokens after the budget
    out = []
    lastrun = None   # (new value) of the shared run at the end of out
    while True:
        seps, ci = h_scan(cur[pos:]); ci += pos
        lo = pos - 1 if lastrun is not None else 1
        mid = {pos + x for x in h_sepruns(cur[pos:])}
        js = [j for j in range(lo, ci) if isrun(cur[j]) and j not in mid and h_scan(cur[j + 1:ci])[0] >= MARGIN]
        if not js: return None
        j = max(js)
        if lastrun is not None and j == pos - 1:
            first = out.pop()          # the shared run, already new
        else:
            out += cur[pos:j]          # unchanged pass tokens (pos..j-1); (pos-1 was the shared run, kept)
            first = cur[j]
        k = ci + 1
        while True:
            W = [first] + cur[j + 1:k]
            whole = W[-1] == '$'
            body = [50] + SEPT + (W[:-1] if whole else W)
            r = sim(body, whole)
            if r[0] == 'halt': return 'HALT'
            if r[0] == 'need' and r[1] == 'A' and isrun(W[-1]) and not whole:
                r2 = sim(body + ST, True)
                if r2[0] == 'ok' and r2[1][-len(ST):] == STR and r2[1][:4] == [49] + SEPT:
                    x = r2[1][4:-len(ST)]
                    out += x; pos = k; lastrun = x[-1]
                    break
            if r[0] == 'need':
                k += 1; continue
            x = r[1]
            if x[:4] != [49] + SEPT: raise AssertionError(('reach', body, x))
            x = x[4:]
            if whole: return out + x + ['$']
            if x[-2:] == W[-2:]:
                return out + x + cur[k:]
            k += 1

if __name__ == '__main__':
    sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
    from tok import round_
    from relax import relaxed
    from scan import parse
    import collections
    C = collections.Counter(); shown = 0
    def check(t):
        global shown
        if not t or type(t[0]) is not list or t[0][0] < 2: return
        T = toks_of(t) + ['$']
        try: got = full_round(T)
        except AssertionError as e: C['reach'] += 1; return
        if got is None: C['none'] += 1; return
        r, _ = round_(t)
        want = 'HALT' if r is None else toks_of(r) + ['$']
        if got == 'HALT' or want == 'HALT':
            C['halt-ok' if got == want else 'halt-bad'] += 1; return
        b = T[0] - 1
        got = [b] + got if b else got
        if got == want: C['ok'] += 1
        else:
            C['bad'] += 1
            if shown < 4: shown += 1; print('BAD', T[:30], '\n want', want[:30], '\n got ', got[:30])
    for s in sys.argv[1:] or []: pass
    tests = ['50 | 3 | 9 "0" 1 "110" 7 "0" 1 "110" 5 "0" 1 "110" 3 | 5', '50 | 4 | 4 "0" 1 "110" 3 | 9 | 3 | 9 | 1 "110" 3 | 9 | 3',
             '50 | 3 | 9 "0" 1 "110" 7 | 2 "1" 4 | 5', '20 | 9 "0" 1 "1" 1 "1" 1 "1" 1 "1" 3 | 5']
    for s in tests: check(parse(s))
    print('tests', dict(C)); C.clear()
    for seed in range(1, 5): relaxed(seed, 3000, 0, watch=check)
    print(dict(C))
