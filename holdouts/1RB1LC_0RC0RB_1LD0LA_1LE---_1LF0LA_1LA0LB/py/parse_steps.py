"""Parse the top-level step theorems of lean/Steps_*.lean into a table."""
import re, glob, json, os, sys
D = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean')

def parse_list(e):
    """'rf (2 * r + 2) false ++ [true, false] ++ X' -> list of items (bit, (a_r, a_s, c)) ; ignores X"""
    e = e.strip()
    out = []
    parts = re.split(r'\s*\+\+\s*', e)
    for p in parts:
        p = p.strip().strip('()').strip()
        if p in ('X', 'v0', 'z', ''):
            continue
        m = re.match(r'rf \(?([^)]*?)\)? (true|false)$', p)
        if m:
            ex = m.group(1); b = m.group(2) == 'true'
            a = {'r': 0, 's': 0, 'c': 0}
            for t in ex.split('+'):
                t = t.strip()
                mm = re.match(r'(\d+) \* (r|s)$', t)
                if mm: a[mm.group(2)] += int(mm.group(1)); continue
                if t in ('r', 's'): a[t] += 1; continue
                a['c'] += int(t)
            out.append((b, a)); continue
        m = re.match(r'\[(.*)\]$', p)
        if m:
            for x in m.group(1).split(','):
                x = x.strip()
                if x: out.append((x == 'true', {'r': 0, 's': 0, 'c': 1}))
            continue
        raise ValueError(p)
    return out

def table(D):
    txt = ''
    for f in sorted(glob.glob(D + '/Steps_*.lean')):
        txt += open(f).read()
    tab = []
    for m in re.finditer(r'theorem (step_\w+) ([^\n]*?) :\n    ∃ z : List Bool, z.length = v0.length \+ (\d+) ∧ val z \+ (\d+) \* (2 \^ \(2 \* r\)|1) \+ (\d+) = (\d+) \* val v0 \+ (\d+) \* (?:2 \^ \(2 \* r\)|1) \+ (\d+) ∧\n      Reach ⟨cons false \(cons false \(app \[([^\]]*)\] \(encU \(?(.*?)\)? Ltop\)\)\), app (hdr\d) \(encV \(?(.*?)\)? R0\), \.D⟩\n        ⟨cons false \(cons false \(app \[([^\]]*)\] \(encU \(?(.*?)\)? Ltop\)\)\), app (hdr\d) \(encV \(?(.*?)\)? R0\), \.D⟩', txt):
        (name, args, dl, A1, _, a1, A, A0, c0, suf0, U0, h0, V0, suf1, U1, h1, V1) = m.groups()
        hv = re.search(r'hv : (.*?) ≤ val v0', args)
        bound = None
        if hv:
            b = hv.group(1)
            mm = re.match(r'2 \^ \(2 \* r \+ (\d+)\)', b)
            bound = ('pow', int(mm.group(1))) if mm else ('const', int(b))
        sufl = lambda s: [x.strip() == 'true' for x in s.split(',') if x.strip()]
        # U0 may be "rf .. ++ [..] ++ (rf (s + 1) true ++ [false] ++ X)"
        rest0 = rest1 = None
        mm = re.match(r'(.*) \+\+ \((rf \(s \+ 1\) true \+\+ \[false\]) \+\+ X\)$', U0)
        if mm: U0 = mm.group(1) + ' ++ X'; rest0 = 'c'
        tab.append(dict(name=name, dlen=int(dl), A1=int(A1), a1=int(a1), A=int(A), A0=int(A0), c0=int(c0),
                        suf0=sufl(suf0), U0=parse_list(U0), h0=int(h0[-1]), V0=parse_list(V0), suf1=sufl(suf1),
                        U1=parse_list(U1), h1=int(h1[-1]), V1=parse_list(V1), bound=bound, rest=rest0, raw_U1=U1, raw_U0=U0, raw_V1=V1, raw_V0=V0, args=args))

    return tab


if __name__ == '__main__':
    tab = table(D)
    json.dump(tab, open('steps.json', 'w'), indent=0)
    print(len(tab))
