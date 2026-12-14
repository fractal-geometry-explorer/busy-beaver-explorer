"""Write lean/WalkCover.lean: the converse of WalkClosed.  At every corresponding state from which the closed map's
walk goes on and stops below the top of the counter, some step of W applies (`cover_*`).

For each step family a lemma `fire_<fam>`: on its digit pattern, with its bound on V, the step applies.  For each
corresponding class a case split on the unread digits (`cover_<class>`): every case is either a family's pattern,
where the bound on V follows from the walk's partial-sum bound d < 2^(7p+4) and the length of the counter, or a
counter that ends too early, where the walk itself fails (a contradiction with the walk stopping).

usage: python3 gen_cover.py > ../lean/WalkCover.lean
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_corr as G

lb, lbits = G.lb, G.lbits
PAIRS, LEN, CANON = G.PAIRS + ', pairsOf_rf0', G.LEN, G.CANON


class Bad(Exception):
    pass


# ---------------------------------------------------------------- families as patterns on X
def fam_pat(t):
    """(runbit or None, run const, literal bits after the run, rest) with rest 'Y' or 'C' (1^(s+1) 0 Z)"""
    U = t['U0']
    run = None
    lits = []
    for b, a in U:
        if a['r']:
            run = (bool(b), a['c'])
        else:
            lits += [bool(b)] * a['c']
    return run, lits, ('C' if t['rest'] == 'c' else 'Y')


def x_text(t, fi, Yname='Y', sname='s', Zname='Z'):
    run, lits, rest = fam_pat(t)
    tail = f"(rf ({sname} + 1) true ++ ([false] ++ {Zname}))" if rest == 'C' else Yname
    L = f"{lbits(lits)} ++ {tail}"
    if run:
        return f"rf (2 * r + {run[1]}) {lb(run[0])} ++ ({L})"
    return L


def guard_text(t, v0e):
    if t['bound'] is None:
        return None
    if t['bound'][0] == 'pow':
        return f"2 ^ (2 * r + {t['bound'][1]}) ≤ {v0e}"
    return f"{t['bound'][1]} ≤ {v0e}"


def fire(t):
    fi = G.fam_info(t)
    nm = fi['nm']
    split = t['raw_V0'] != 'v0'
    bit = 1 if t['raw_V0'].startswith('[true]') else 0
    v0e = '(vv / 2)' if split else 'vv'
    g = guard_text(t, v0e)
    args = ('(r : Nat) ' if fi['has_r'] else '') + ('(s : Nat) (Z : List Bool)' if fi['has_s'] else '(Y : List Bool)') + \
        ' (lv vv : Nat)'
    hyps = (f' (hg : {g})' if g else '') + (f' (hp : vv % 2 = {bit}) (h1 : 1 ≤ lv)' if split else '')
    run, lits, rest = fam_pat(t)
    L = [f"theorem fire_{nm} {args}{hyps} :",
         f"    stepW {lbits(t['suf0'])} {lb(t['h0'])} ({x_text(t, fi)}) lv vv ≠ none := by",
         f"  refine stepW_some f_{nm} (by simp only [fams, List.mem_cons, true_or, or_true]) _ _ _ _ _ ?_",
         f"  unfold f_{nm}"]
    if run:
        m = f"matchRun_pat {lb(run[0])} {run[1]} {lb(lits[0])} {lbits(lits[1:])} _ r (by decide)"
    else:
        m = "stripL_app _ _"
    L.append(f"  rw [if_pos ⟨rfl, rfl⟩, {m}]")
    L.append("  dsimp only")
    if fi['has_s']:
        L.append("  rw [matchC_pat]")
        L.append("  dsimp only")
    conds = ([] if not split else ['hp', 'h1']) + (['hg'] if g else [])
    if split:
        cond = f"⟨{', '.join(conds)}⟩"
    elif g:
        cond = 'hg'
    else:
        cond = 'trivial'
    L.append(f"  rw [if_pos {cond}]")
    L.append("  exact Option.some_ne_none _")
    L.append("")
    return "\n".join(L)


# ---------------------------------------------------------------- symbolic walks with several run variables
# tokens: ('lit', b) | ('run', b, c, var) = rf (2 * var + c) b | ('rfx', b, text) an opaque run (only in a tail)

def tok_text(toks):
    parts, lits = [], []

    def flush():
        if lits:
            parts.append(lbits(lits)); lits.clear()
    for tk in toks:
        if tk[0] == 'lit':
            lits.append(tk[1])
        else:
            flush()
            if tk[0] == 'run':
                parts.append(f'rf (2 * {tk[3]} + {tk[2]}) {lb(tk[1])}')
            elif tk[0] == 'rfx':
                parts.append(f'rf ({tk[2]}) {lb(tk[1])}')
            else:
                parts.append(tk[1])
    flush()
    if not parts:
        return '[]'
    s = parts[-1]
    for q in reversed(parts[:-1]):
        s = f'{q} ++ ({s})'
    return s


def inv_inc(toks):
    """R with inc R = X for a fully known X (tokens without variables at the end, or with)"""
    out = []
    for i, tk in enumerate(toks):
        if tk == ('lit', False):
            out.append(('lit', True)); continue
        if tk[0] == 'run' and tk[1] is False:
            out.append(('run', True, tk[2], tk[3])); continue
        if tk == ('lit', True):
            return out + [('lit', False)] + toks[i + 1:], True
        if tk[0] == 'var':
            raise Bad('inv_inc on open X')
        raise Bad('inv_inc: unexpected ' + str(tk))
    return out, False      # all zeros: R all ones


def atoms_items(toks):
    """concrete R (no var): pairs, runs aligned; an odd last digit is paired with 0"""
    out, splits, pos = [], [], 0
    for tk in toks:
        if tk[0] == 'lit':
            out.append(('b', tk[1])); pos += 1
        elif tk[0] == 'run':
            b, c, v = tk[1], tk[2], tk[3]
            if (pos + c) % 2 == 0:
                f, bk = c, 0
            else:
                if c < 1:
                    raise Bad('cannot align')
                f, bk = c - 1, 1
            splits.append((b, c, f, bk, v))
            out += [('b', b)] * f + [('R2', b, v)] + [('b', b)] * bk
            pos += c
        else:
            raise Bad('open token in a closed R: ' + str(tk))
    items, i = [], 0
    while i < len(out):
        a = out[i]
        if a[0] == 'R2':
            items.append(('prun', a[1], a[2])); i += 1; continue
        nb = out[i + 1] if i + 1 < len(out) else ('b', False)
        if nb[0] != 'b':
            raise Bad('misaligned')
        items.append(('pair', a[1], nb[1])); i += 2
    return items, splits


def render(items):
    s = '[]'
    for it in reversed(items):
        if it[0] == 'prun':
            s = f"rf {it[2]} ({lb(it[1])}, {lb(it[1])}) ++ ({s})"
        else:
            s = f"({lb(it[1])}, {lb(it[2])}) :: ({s})"
    return s


def sim_none(items, st):
    """the walk over a closed R ends without stopping (or stops with nothing after): returns the calc steps"""
    steps = []
    s = dict(st)
    for j, it in enumerate(items):
        if it[0] == 'prun':
            b = it[1]
            if b and not s['borrow']:
                kind = 'skip11'
            elif not b and s['borrow']:
                kind = 'skip00'
            else:
                raise Bad('run not skipped')
            s = dict(s, k=f"{s['k']} + {it[2]}")
            steps.append((j + 1, kind, dict(s)))
            continue
        a, b = it[1], it[2]
        pv = int(a) + 2 * int(b)
        v = G.lower(s['borrow'], pv)
        k = s['k']
        if v == 3:
            s = dict(s, borrow=s['borrow'] and pv == 0, k=f"{k} + 1")
        elif s['mode'] == 'O' and v == 1:
            if items[j + 1:]:
                raise Bad('walk stops inside a short counter')
            steps.append((j + 1, 'lit', None))
            return steps
        else:
            p2 = f"{s['p']} + ({k}) + 1"
            if s['mode'] == 'O':
                s = dict(mode='O' if v == 0 else 'Q', flag=s['flag'] if v == 0 else 'false', borrow=(v == 0), k='0',
                         p=p2, d=f"({s['d']}) * 2 ^ (5 * ({k} + 1)) + termO ({k})")
            else:
                if s['flag'] not in ('true', 'false'):
                    raise Bad('symbolic flag in Q')
                s = dict(mode='Q' if v == 0 else 'O', flag='true' if v == 0 else s['flag'], borrow=True, k='0', p=p2,
                         d=f"({s['d']}) * 2 ^ (5 * ({k} + 1)) + termQ {s['flag']} ({k}) {v}")
        steps.append((j + 1, 'lit', dict(s)))
    return steps


def none_proof(items, splits, st0, Rtxt, ind):
    steps = sim_none(items, st0)
    P = render(items)
    L = []
    rws = ', '.join(f"show rf (2 * {v} + {c}) {lb(b)} = rf {f} {lb(b)} ++ (rf (2 * {v}) {lb(b)} ++ rf {bk} {lb(b)}) "
                    f"from rf_split3 {v} {f} {bk} {lb(b)}" for (b, c, f, bk, v) in splits)
    L.append(f"{ind}have hP : pairsOf ({Rtxt}) = {P} := by")
    if rws:
        L.append(f"{ind}  rw [{rws}] <;> simp only [{PAIRS}]")
    else:
        L.append(f"{ind}  simp only [{PAIRS}]")
    L.append(f"{ind}have hz : walkAux (pairsOf ({Rtxt})) .{st0['mode']} {st0['flag']} {lb(st0['borrow'])} 0 p d = none := by")
    L.append(f"{ind}  rw [hP]")
    chunks = []
    for (j, kind, s) in steps:
        if kind == 'lit' and chunks and chunks[-1][1] == 'lit':
            chunks[-1] = (j, 'lit', s)
        else:
            chunks.append((j, kind, s))

    def wa(j, s):
        return (f"walkAux ({render(items[j:])}) .{s['mode']} {s['flag']} {lb(s['borrow'])} ({s['k']}) ({s['p']}) "
                f"({s['d']})")
    L.append(f"{ind}  calc {wa(0, st0)}")
    for n_, (j, kind, s) in enumerate(chunks):
        last = n_ == len(chunks) - 1
        rhs = 'none' if last else wa(j, s)
        prf = 'rfl' if kind == 'lit' else f"walkAux_{kind} _ _ _ _ _ _ _"
        if last and kind != 'lit':
            L.append(f"{ind}      _ = {wa(j, s)} := {prf}")
            L.append(f"{ind}      _ = none := rfl")
            continue
        L.append(f"{ind}      _ = {rhs} := {prf}")
    if not chunks:
        L.append(f"{ind}      _ = none := rfl")
    L.append(f"{ind}have hw' : walkAux (pairsOf ({Rtxt})) .{st0['mode']} {st0['flag']} {lb(st0['borrow'])} 0 p d = some (i, b, δ) := hw")
    L.append(f"{ind}rw [hz] at hw'")
    L.append(f"{ind}cases hw'")
    return L


# ---------------------------------------------------------------- classes
CLASSES = [  # (tag, cls, h, beta)
    ('a', 'a', False, None), ('b', 'b', True, None),
    ('c00', 'c', False, False), ('c01', 'c', False, True), ('c10', 'c', True, False), ('c11', 'c', True, True),
    ('d0', 'd', False, None), ('d1', 'd', True, None), ('e', 'e', True, None)]
SUF = {'a': [True], 'b': [True, False, False], 'c': [True, False, False, True], 'd': [True, False, False, False],
       'e': [True, False, False, False]}


def fams_for(cls, h):
    return [t for t in G.T if t['suf0'] == SUF[cls] and bool(t['h0']) == h]


def r_of_class(cls, beta, xtoks):
    if cls == 'b':
        return xtoks, None
    if cls == 'c':
        return [('lit', beta)] + xtoks, None
    if cls == 'd':
        return [('lit', False)] + xtoks, None
    R, has1 = inv_inc(xtoks)
    if cls == 'e':
        R = [('lit', True)] + R
    return R, has1


def leaf_R_lean(cls, beta, xtoks, ind):
    """Lean lines that make R explicit (classes a, e) and the text of the walked list"""
    if cls in ('b', 'c', 'd'):
        return [], None
    # X = inc R  ->  R explicit
    lead0 = []
    i = 0
    while i < len(xtoks) and (xtoks[i] == ('lit', False) or (xtoks[i][0] == 'run' and xtoks[i][1] is False)):
        lead0.append(xtoks[i]); i += 1
    if i < len(xtoks) and xtoks[i] == ('lit', True):
        if len(lead0) == 1 and lead0[0][0] == 'run':
            A = f"2 * {lead0[0][3]} + {lead0[0][2]}"
        elif all(x[0] == 'lit' for x in lead0):
            A = str(len(lead0))
        else:
            raise Bad('mixed zeros')
        rest = tok_text(xtoks[i + 1:])
        return [f"{ind}have hR := inc_eq_rf ({A}) R ({rest}) hXi.symm", f"{ind}subst hR"], None
    if i == len(xtoks):
        if len(lead0) == 1 and lead0[0][0] == 'run':
            A = f"2 * {lead0[0][3]} + {lead0[0][2]}"
        elif all(x[0] == 'lit' for x in lead0):
            A = str(len(lead0))
        else:
            raise Bad('mixed zeros')
        return [f"{ind}have hR := inc_allzero ({A}) R (by rw [← hXi] <;> simp only [List.append_nil])", f"{ind}subst hR"], None
    raise Bad('leaf R')


def rtext_class(cls, beta):
    return {'a': 'R', 'b': 'X', 'c': f'{lb(beta)} :: X', 'd': 'false :: X', 'e': 'true :: R'}[cls]


def cover(tag, cls, h, beta):
    fams = fams_for(cls, h)
    pats = [(t, fam_pat(t)) for t in fams]
    runbits = {p[0][0] for _, p in pats if p[0]}
    assert len(runbits) == 1, runbits
    rb = runbits.pop()
    T0 = min(p[0][1] for _, p in pats if p[0])
    cin, ein_f, inrel = G.IN[cls]
    ein = ein_f(h)
    mode0 = 'Q' if cls in ('a', 'b') else 'O'
    flag0 = {'a': 'false', 'b': 'true'}.get(cls, 'flag')
    borrow0 = {'a': False, 'b': True, 'c': beta, 'd': True, 'e': False}[cls]
    st0 = dict(mode=mode0, flag=flag0, borrow=borrow0, k='0', p='p', d='d')
    RT = rtext_class(cls, beta)
    args = '(n lv vv : Nat) (X : List Bool)' + (' (R : List Bool)' if cls in ('a', 'e') else '') + \
        (' (flag : Bool)' if cls in ('c', 'd', 'e') else '') + ' (p d D i : Nat) (b : Bool) (δ : Nat)'
    L = [f"theorem cover_{tag} {args}",
         f"    (hT : vv + D = 2 ^ lv){' (hXi : X = inc R)' if cls in ('a', 'e') else ''} (hl : {inrel}) (hD : {cin} * D = d + {ein})",
         f"    (hd : d < 2 ^ (7 * p + 4)) (hn : 2 * p + ({RT}).length ≤ n + 1) (hi : 2 * i + 2 ≤ 2 * p + ({RT}).length)",
         f"    (hw : walkAux (pairsOf ({RT})) .{mode0} {flag0} {lb(borrow0)} 0 p d = some (i, b, δ)) :",
         f"    stepW {lbits(SUF[cls])} {lb(h)} X lv vv ≠ none := by",
         f"  obtain ⟨t, Xr, rfl, hXr⟩ := lead_split_{'T' if rb else 'F'} X"]
    nb = not rb
    ctr = [0]

    def fresh(base):
        ctr[0] += 1
        return f"{base}{ctr[0]}"

    def runtok(c):
        return ('run', rb, c, 'r')

    def leaf_family(t, xtoks, var, ind, sv=None):
        """X = the pattern of family t with Y := var (or s := sv, Z := var)"""
        fi = G.fam_info(t)
        nm = fi['nm']
        out = []
        out += leaf_R_lean(cls, beta, xtoks, ind)[0]
        # the walk over the pattern: mp lemma of gen_corr
        ctag = cls + ('' if beta is None else ('1' if beta else '0'))
        # pattern R text, with the leaf's variable names
        Rp, _ = r_of_class(cls, beta, xtoks)
        Rtxt = tok_text(Rp)
        out.append(f"{ind}have hw' : walkAux (pairsOf ({Rtxt})) .{mode0} {flag0} {lb(borrow0)} 0 p d = some (i, b, δ) := hw")
        out.append(f"{ind}rw [mp_{nm}_{ctag}] at hw'")
        stop = not t['suf1']
        # the length facts
        name_, nargs, _txt = G.lemma(t, fi, cls, beta)   # recompute the run, to know I or P'
        info = LAST[0]
        if stop:
            out.append(f"{ind}simp only [Option.some.injEq, Prod.mk.injEq] at hw'")
            out.append(f"{ind}obtain ⟨hI, -, -⟩ := hw'")
            Iconst = info['I']
        else:
            out.append(f"{ind}have hge := walkAux_ge _ _ _ _ _ _ _ _ _ _ hw'")
            Iconst = info['P1']
        out.append(f"{ind}simp only [{LEN}] at hn hi")
        # the bound on V
        split = t['raw_V0'] != 'v0'
        bit = 1 if t['raw_V0'].startswith('[true]') else 0
        v0e = '(vv / 2)' if split else 'vv'
        g = guard_text(t, v0e)
        has_r = fi['has_r']
        o = {'a': 0, 'b': -1}.get(cls, 1)
        ival = eval(Iconst.replace('p', '0').replace('r', '0'))
        m = (2 * ival + 2 if stop else 2 * ival + 4) - 1 + o
        M = 2 ** m
        if g:
            out.append(f"{ind}have hg : {g} := by")
            k2 = ind + '  '
            out.append(f"{k2}have hA := one_le_pow2 (7 * p)")
            if has_r:
                out.append(f"{k2}have hB := one_le_pow2 (2 * r)")
                out.append(f"{k2}have hPA : 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_right _ (by omega)")
                out.append(f"{k2}have hPB : 2 ^ (2 * r) ≤ 2 ^ (7 * p) * 2 ^ (2 * r) := Nat.le_mul_of_pos_left _ (by omega)")
                PA = "2 ^ (7 * p) * 2 ^ (2 * r)"
                ex = f"7 * p + 2 * r + {m}"
                rw = "Nat.pow_add, Nat.pow_add"
            else:
                PA = "2 ^ (7 * p)"
                ex = f"7 * p + {m}"
                rw = "Nat.pow_add"
            out.append(f"{k2}have hM : {PA} * {M} ≤ 2 ^ lv := by")
            out.append(f"{k2}  rw [show {PA} * {M} = 2 ^ ({ex}) by rw [{rw}] <;> rfl]")
            out.append(f"{k2}  exact Nat.pow_le_pow_right (by decide) (by omega)")
            out.append(f"{k2}have h16 : 2 ^ (7 * p + 4) = 2 ^ (7 * p) * 16 := by rw [Nat.pow_add] <;> rfl")
            if t['bound'][0] == 'pow':
                gg = t['bound'][1]
                out.append(f"{k2}have hgg : 2 ^ (2 * r + {gg}) = 2 ^ (2 * r) * {2 ** gg} := by rw [Nat.pow_add] <;> rfl")
            out.append(f"{k2}omega")
        fargs = ('r ' if has_r else '') + (f's {var}' if fi['has_s'] else var) + ' lv vv' + (' hg' if g else '')
        if split:
            other = [x for x in fams if G.fam_info(x)['nm'] == nm[:-1] + ('0' if nm.endswith('1') else '1')]
            assert other
            onm = G.fam_info(other[0])['nm']
            n0, n1 = (nm, onm) if bit == 0 else (onm, nm)
            out.append(f"{ind}rcases Nat.mod_two_eq_zero_or_one vv with hp | hp")
            out.append(f"{ind}· exact fire_{n0} {fargs} hp (by omega)")
            out.append(f"{ind}· exact fire_{n1} {fargs} hp (by omega)")
        else:
            out.append(f"{ind}exact fire_{nm} {fargs}")
        return out

    def leaf_none(xtoks, ind):
        out = []
        out += leaf_R_lean(cls, beta, xtoks, ind)[0]
        Rp, _ = r_of_class(cls, beta, xtoks)
        items, splits = atoms_items(Rp)
        out += none_proof(items, splits, st0, tok_text(Rp), ind)
        return out

    def matches(cands, lits):
        """candidates whose literal list starts with lits"""
        return [(t, p) for (t, p) in cands if p[1][:len(lits)] == lits or (len(p[1]) < len(lits) and False)]

    def subtree(prefix, cands, lits, var, ind):
        """X = prefix ++ lits ++ var, var unknown"""
        out = []
        xt = prefix + [('lit', b) for b in lits]
        # a family whose pattern ends here with an open rest
        done = [(t, p) for (t, p) in cands if p[1] == lits and p[2] == 'Y']
        crest = [(t, p) for (t, p) in cands if p[1] == lits and p[2] == 'C']
        longer = [(t, p) for (t, p) in cands if len(p[1]) > len(lits) and p[1][:len(lits)] == lits]
        if done:
            assert len(done) <= 2 and not longer and not crest, (lits, [x[0]['name'] for x in done + longer + crest])
            return leaf_family(done[0][0], xt + [('var', var)], var, ind)
        if crest:
            # var = rf w true ++ Yr
            w, Yr = fresh('w'), fresh('Y')
            out.append(f"{ind}obtain ⟨{w}, {Yr}, rfl, h{Yr}⟩ := lead_split_T {var}")
            out.append(f"{ind}rcases (by omega : {w} = 0 ∨ 1 ≤ {w}) with h{w} | h{w}")
            out.append(f"{ind}· subst h{w}")
            # w = 0: var = Yr, Yr = [] or false :: _
            sub = []
            Z = fresh('Z')
            sub.append(f"rcases h{Yr} with rfl | ⟨{Z}, rfl⟩")
            # Yr = []
            sub.append("· simp only [List.replicate_zero, List.nil_append] at *")
            sub += ['  ' + x for x in leaf_none(xt, '')]
            sub.append("· simp only [List.replicate_zero, List.nil_append] at *")
            sub += ['  ' + x for x in subtree(prefix, longer, lits + [False], Z, '')]
            out += [ind + '  ' + x for x in sub]
            out.append(f"{ind}· obtain ⟨s, rfl⟩ : ∃ s, {w} = s + 1 := ⟨{w} - 1, by omega⟩")
            Z2 = fresh('Z')
            out.append(f"{ind}  rcases h{Yr} with rfl | ⟨{Z2}, rfl⟩")
            # Yr = []: the ones run to the end; split its parity
            q = fresh('q')
            out.append(f"{ind}  · obtain ⟨{q}, rfl | rfl⟩ : ∃ {q}, s = 2 * {q} ∨ s = 2 * {q} + 1 := ⟨s / 2, by omega⟩")
            for c in (1, 2):
                xx = xt + [('run', True, c, q)]
                out.append(f"{ind}    · have e : rf ({'2 * ' + q} {'' if c == 1 else '+ 1 '}+ 1) true = rf (2 * {q} + {c}) true := rfl")
                out.append(f"{ind}      rw [e] at *")
                out.append(f"{ind}      try simp only [List.append_nil] at *")
                out += [ind + '      ' + x for x in leaf_none(xx, '')]
            out.append(f"{ind}  · skip")
            fam = crest[0][0]
            xx = xt + [('lit', True), ('rfx', True, 's'), ('lit', False), ('var', Z2)]
            out += [ind + '    ' + x for x in leaf_family(fam, xx, Z2, '', sv='s')]
            return out
        # branch on the next digit
        Z = fresh('Z')
        out.append(f"{ind}rcases {var} with _ | ⟨y, {Z}⟩")
        out.append(f"{ind}· try simp only [List.append_nil] at *")
        out += [ind + '  ' + x for x in leaf_none(xt, '')]
        out.append(f"{ind}· cases y")
        for bb in (False, True):
            c2 = [(t, p) for (t, p) in longer if p[1][len(lits)] == bb] + \
                 [(t, p) for (t, p) in cands if p[1] == lits + [bb]]
            c2 = list({id(x[0]): x for x in c2}.values())
            out.append(f"{ind}  · skip")
            if not c2:
                # nothing starts like this: the counter is X = ... b var', walk must fail -- not expected
                raise Bad(f'no family for {lits + [bb]}')
            out += [ind + '    ' + x for x in subtree(prefix, c2, lits + [bb], Z, '')]
        return out

    # the run length t
    body = []
    small = list(range(T0))
    body.append(f"rcases (by omega : t < {T0} ∨ {T0} ≤ t) with ht | ht")
    body.append(f"· rcases (by omega : {' ∨ '.join(f't = {k}' for k in small)}) with {' | '.join(['rfl'] * len(small))}")
    for k in small:
        cands = [(t, p) for (t, p) in pats if p[0] is None and len([x for x in p[1][:k + 1]]) > k
                 and p[1][:k] == [rb] * k and p[1][k] == nb]
        body.append("  · skip")
        sub = []
        Z = fresh('Z')
        sub.append(f"rcases hXr with rfl | ⟨{Z}, rfl⟩")
        sub.append("· try simp only [List.append_nil] at *")
        sub += ['  ' + x for x in leaf_none([('lit', rb)] * k, '')]
        sub.append("· skip")
        cc = [(t, (None, p[1][k + 1:], p[2])) for (t, p) in cands]
        if not cc:
            raise Bad(f'no family for t={k}')
        sub += ['  ' + x for x in subtree([('lit', rb)] * k + [('lit', nb)], cc, [], Z, '')]
        body += ['    ' + x for x in sub]
    body.append(f"· obtain ⟨r, rfl | rfl⟩ : ∃ r, t = 2 * r + {T0} ∨ t = 2 * r + {T0 + 1} := ⟨(t - {T0}) / 2, by omega⟩")
    for c in (T0, T0 + 1):
        cands = [(t, p) for (t, p) in pats if p[0] and p[0][1] == c]
        body.append("  · skip")
        sub = []
        Z = fresh('Z')
        sub.append(f"rcases hXr with rfl | ⟨{Z}, rfl⟩")
        sub.append("· try simp only [List.append_nil] at *")
        sub += ['  ' + x for x in leaf_none([runtok(c)], '')]
        sub.append("· skip")
        cc = [(t, (None, p[1][1:], p[2])) for (t, p) in cands if p[1][0] == nb]
        if not cc:
            raise Bad(f'no family for run {c}')
        sub += ['  ' + x for x in subtree([runtok(c), ('lit', nb)], cc, [], Z, '')]
        body += ['    ' + x for x in sub]
    L += ['  ' + x for x in body]
    L.append("")
    return "\n".join(L)


LAST = [None]
_orig_sim = G.simulate


def _sim(t, fi, items, tail, st):
    res = _orig_sim(t, fi, items, tail, st)
    steps, end, terms, chain = res
    if end[0] == 'stop':
        LAST[0] = dict(I=end[1])
    else:
        LAST[0] = dict(P1=end[1]['p'])
    return res


G.simulate = _sim

HEAD = '''import WalkCoverKit

/-! Written by `py/gen_cover.py`; do not edit.  Some step applies at every corresponding state where the walk goes on. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

theorem lead_split_T (X : List Bool) : ∃ t Xr, X = rf t true ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = false :: Z) := by
  simpa using lead_split true X

theorem lead_split_F (X : List Bool) : ∃ t Xr, X = rf t false ++ Xr ∧ (Xr = [] ∨ ∃ Z, Xr = true :: Z) := by
  simpa using lead_split false X

'''


def main():
    only = sys.argv[1:]
    out = [HEAD]
    for t in G.T:
        out.append(fire(t))
    for tag, cls, h, beta in CLASSES:
        if only and tag not in only:
            continue
        out.append(cover(tag, cls, h, beta))
    out.append("end H49767\n")
    print("\n".join(out))


if __name__ == '__main__':
    main()
