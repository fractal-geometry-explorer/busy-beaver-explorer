"""Write the correspondence lemmas: each step of the walk W (lean/WalkSteps.lean) matches the closed map of
lean/DeltaBound.lean.

For every step family and every corresponding state (WalkMapKit.Corr) it can start from, one lemma `cs_<fam>_<class>`:
the step either leaves the map one or more terms further, again in a corresponding state, or ends the walk where the
map stops (WalkCorrKit.MapNext).  The map side is a symbolic run of `walkAux` over the family's digit pattern
(a calc chain of `rfl` steps and skips over runs of pairs), the arithmetic is one polynomial identity per lemma.
Then one lemma `corr_<fam> : CorrStep f_<fam>` per family that dispatches on the class.

usage: python3 gen_corr.py OUTDIR   (writes OUTDIR/WalkCorr_<group>.lean and prints the group module names)
"""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import parse_steps as PS

T = PS.table(os.environ.get('STEPS_DIR', os.path.join(HERE, '..', 'lean')))

def lb(b): return 'true' if b else 'false'
def lbits(bs): return '[' + ', '.join(lb(b) for b in bs) + ']'

CANON = ('List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, '
         'List.append_nil, List.singleton_append')
PAIRS = CANON + ', pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons'
LEN = 'List.length_append, List.length_replicate, List.length_cons, List.length_nil'
VALS = ('val_append, val, val_replicate_false, ' + LEN)
NATNORM = ('Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, '
           'Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, '
           'ite_false, Bool.false_eq_true')
ITE = 'ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true'


class Skip(Exception):
    pass


# tokens: ('lit', b) | ('run', b, c) = rf (2 * r + c) b | ('srun', b) = rf s b | ('var', name)

def fam_info(t):
    nm = t['name'][len('step_'):]
    U = t['U0']
    has_r = any(a['r'] for _, a in U)
    has_s = t['rest'] == 'c'
    toks = []
    for b, a in U:
        if a['r']:
            toks.append(('run', bool(b), a['c']))
        else:
            toks += [('lit', bool(b))] * a['c']
    toks.append(('var', 'Y'))
    if has_s:
        xo = [('srun', False), ('lit', True), ('var', 'Z')]
        xo_txt = '(rf s false ++ [true] ++ Z)'
    else:
        xo = [('var', 'Y')]
        xo_txt = 'Y'
    return dict(nm=nm, has_r=has_r, has_s=has_s, X=toks, Xo=xo, Xo_txt=xo_txt)


def expand(toks, fi):
    out = []
    for tk in toks:
        if tk == ('var', 'Y') and fi['has_s']:
            out += [('lit', True), ('srun', True), ('lit', False), ('var', 'Z')]
        else:
            out.append(tk)
    return out


def inv_inc(toks):
    """R with inc R = X: (R tokens, Lean text of the number of leading zeros of X, tokens after X's first 1)"""
    out = []
    A = None
    nlit = 0
    for i, tk in enumerate(toks):
        if tk == ('lit', False):
            if A is not None:
                raise Skip('zeros after run')
            out.append(('lit', True)); nlit += 1; continue
        if tk[0] == 'run' and tk[1] is False:
            if nlit or A is not None:
                raise Skip('run after zeros')
            out.append(('run', True, tk[2])); A = f'2 * r + {tk[2]}'; continue
        if tk[0] == 'srun' and tk[1] is False:
            if nlit or A is not None:
                raise Skip('srun after zeros')
            out.append(('srun', True)); A = 's'; continue
        if tk == ('lit', True):
            rest = toks[i + 1:]
            return out + [('lit', False)] + rest, (A if A is not None else str(nlit)), rest
        raise Skip('no 1 to carry into')
    raise Skip('no 1')


def tok_text(toks):
    parts = []
    lits = []

    def flush():
        if lits:
            parts.append(lbits(lits)); lits.clear()
    for tk in toks:
        if tk[0] == 'lit':
            lits.append(tk[1])
        else:
            flush()
            if tk[0] == 'run':
                parts.append(f'rf (2 * r + {tk[2]}) {lb(tk[1])}')
            elif tk[0] == 'srun':
                parts.append(f'rf s {lb(tk[1])}')
            else:
                parts.append(tk[1])
    flush()
    if not parts:
        return '[]'
    s = parts[-1]
    for q in reversed(parts[:-1]):
        s = f'{q} ++ ({s})'
    return s


def make_atoms(toks):
    out = []
    pos = 0
    split = None
    for tk in toks:
        if tk[0] == 'lit':
            out.append(('b', tk[1])); pos += 1
        elif tk[0] == 'run':
            b, c = tk[1], tk[2]
            if (pos + c) % 2 == 0:
                f, bk = c, 0
            else:
                if c < 1:
                    raise Skip('cannot align run')
                f, bk = c - 1, 1
            split = (b, c, f, bk)
            out += [('b', b)] * f + [('R2', b)] + [('b', b)] * bk
            pos += c
        else:
            out.append(tk)
    return out, split


def make_items(atoms):
    items = []
    i = 0
    while i < len(atoms):
        a = atoms[i]
        if a[0] == 'R2':
            items.append(('prun', a[1])); i += 1; continue
        if a[0] == 'b' and i + 1 < len(atoms) and atoms[i + 1][0] == 'b':
            items.append(('pair', a[1], atoms[i + 1][1])); i += 2; continue
        break
    tail = []
    for a in atoms[i:]:
        if a[0] == 'R2':
            raise Skip('run in tail')
        tail.append(('lit', a[1]) if a[0] == 'b' else a)
    return items, tail


def lower(borrow, pv):
    return (3 if pv == 0 else pv - 1) if borrow else pv


def target(t, fi, s, rem):
    if not t['suf1']:
        return None
    S1 = [True] + [bool(x) for x in t['suf1'][1:]]
    h1 = bool(t['h1'])
    mode, flag, borrow = s['mode'], s['flag'], s['borrow']
    Xo = fi['Xo']
    if S1 == [True] and not h1 and mode == 'Q' and flag == 'false' and not borrow:
        cls = 'a'; Rp = inv_inc(Xo)[0]
    elif S1 == [True, False, False] and h1 and mode == 'Q' and flag == 'true' and borrow:
        cls = 'b'; Rp = Xo
    elif S1 == [True, False, False, True] and mode == 'O':
        cls = 'c'; Rp = [('lit', borrow)] + Xo
    elif S1 == [True, False, False, False] and mode == 'O' and borrow:
        cls = 'd'; Rp = [('lit', False)] + Xo
    else:
        return None
    return (cls, Rp) if Rp == rem else None


def simulate(t, fi, items, tail, st):
    steps = []
    terms = []
    chain = []
    s = dict(st)
    for j, it in enumerate(items):
        if it[0] == 'prun':
            b = it[1]
            if b and not s['borrow']:
                kind = 'skip11'
            elif not b and s['borrow']:
                kind = 'skip00'
            else:
                raise Skip('run not skipped')
            s = dict(s, k=f"{s['k']} + r")
            steps.append((j + 1, kind, dict(s)))
            continue
        a, b = it[1], it[2]
        pv = int(a) + 2 * int(b)
        v = lower(s['borrow'], pv)
        k = s['k']
        if v == 3:
            s = dict(s, borrow=s['borrow'] and pv == 0, k=f"{k} + 1")
            steps.append((j + 1, 'lit', dict(s)))
            continue
        p2 = f"{s['p']} + ({k}) + 1"
        if s['mode'] == 'O':
            if v == 1:
                if items[j + 1:] or len(tail) != 2 or tail[0][0] != 'lit' or tail[1] != ('var', 'Y'):
                    raise Skip('stop not right before Y')
                c = tail[0][1]
                terms.append(('S', k, c))
                delta = f"({s['d']}) * 2 ^ (5 * ({k} + 1)) + termStop ({k}) {lb(c)}"
                steps.append((j + 1, 'lit', None))
                return steps, ('stop', p2, c, delta), terms, chain
            terms.append(('O', k))
            chain.append((s['d'], s['p'], k, f"termO ({k})", 'termO_lt _'))
            s = dict(mode='O' if v == 0 else 'Q', flag=s['flag'] if v == 0 else 'false', borrow=(v == 0), k='0',
                     p=p2, d=f"({s['d']}) * 2 ^ (5 * ({k} + 1)) + termO ({k})")
        else:
            if s['flag'] not in ('true', 'false'):
                raise Skip('symbolic flag in Q')
            terms.append(('Q', s['flag'], k, v))
            chain.append((s['d'], s['p'], k, f"termQ {s['flag']} ({k}) {v}", 'termQ_lt _ _ _'))
            s = dict(mode='Q' if v == 0 else 'O', flag='true' if v == 0 else s['flag'], borrow=True, k='0', p=p2,
                     d=f"({s['d']}) * 2 ^ (5 * ({k} + 1)) + termQ {s['flag']} ({k}) {v}")
        steps.append((j + 1, 'lit', dict(s)))
        rest_items = items[j + 1:]
        if any(x[0] == 'prun' for x in rest_items):
            continue
        rem = [('lit', x) for x2 in rest_items for x in x2[1:]] + tail
        res = target(t, fi, s, rem)
        if res:
            return steps, ('next', s, res, rest_items), terms, chain
    raise Skip('walk did not reach a corresponding state')


def render_items(items, tail, stop):
    if stop:
        s = f"({lb(tail[0][1])}, Y.headD false) :: pairsOf Y.tail"
    else:
        s = f"pairsOf ({tok_text(tail)})"
    for it in reversed(items):
        if it[0] == 'prun':
            s = f"rf r ({lb(it[1])}, {lb(it[1])}) ++ ({s})"
        else:
            s = f"({lb(it[1])}, {lb(it[2])}) :: ({s})"
    return s


def wa(items, tail, stop, j, s):
    return (f"walkAux ({render_items(items[j:], tail, stop)}) .{s['mode']} {s['flag']} {lb(s['borrow'])} ({s['k']}) "
            f"({s['p']}) ({s['d']})")


def calc_lines(items, tail, stop, st0, steps, ind):
    chunks = []
    for (j, kind, s) in steps:
        if kind == 'lit' and chunks and chunks[-1][1] == 'lit':
            chunks[-1] = (j, 'lit', s)
        else:
            chunks.append((j, kind, s))
    lines = [f"{ind}calc {wa(items, tail, stop, 0, st0)}"]
    for i, (j, kind, s) in enumerate(chunks):
        last = i == len(chunks) - 1
        rhs = '_' if last else wa(items, tail, stop, j, s)
        prf = 'rfl' if kind == 'lit' else f"walkAux_{kind} _ _ _ _ _ _ _"
        lines.append(f"{ind}    _ = {rhs} := {prf}")
    return lines


def term_fact(tm):
    if tm[0] == 'O':
        K = tm[1]
        return (f"termO_add ({K})", f"((termO ({K}) : Nat) : Int) = 3 * ((2 ^ (7 * ({K}) + 7) : Nat) : Int) - "
                f"((2 ^ (5 * ({K}) + 5) : Nat) : Int)")
    if tm[0] == 'Q':
        _, fl, K, v = tm
        P = lambda a, b: f"((2 ^ ({a} * ({K}) + {b}) : Nat) : Int)"
        lhs = f"((termQ {fl} ({K}) {v} : Nat) : Int)"
        if fl == 'false':
            rhs = {0: f"{P(7, 9)} - 3 * {P(5, 6)}", 2: f"{P(7, 9)} + 10 - 3 * {P(5, 6)}",
                   1: f"{P(7, 10)} - 3 * {P(5, 6)} - 2"}[v]
        else:
            rhs = {0: f"{P(7, 10)} - {P(5, 7)}", 2: f"{P(7, 10)} + 10 - {P(5, 7)}",
                   1: f"{P(7, 11)} - {P(5, 7)} - 2"}[v]
        return (f"termQ_{'T' if fl == 'true' else 'F'}{v}_add ({K})", f"{lhs} = {rhs}")
    _, K, c = tm
    P = lambda a, b: f"((2 ^ ({a} * ({K}) + {b}) : Nat) : Int)"
    return (f"termStop_{'T' if c else 'F'}_add ({K})",
            f"((termStop ({K}) {lb(c)} : Nat) : Int) = {'' if c else '1 + '}3 * {P(7, 8)} - {P(5, 5)}")


IN = {'a': (8, lambda h: 16, 'lv = n + 5 * p'), 'b': (16, lambda h: 32, 'lv + 1 = n + 5 * p'),
      'c': (4, lambda h: 12 if h else 14, 'lv = n + 5 * p + 1'), 'd': (4, lambda h: 8 if h else 10, 'lv = n + 5 * p + 1'),
      'e': (4, lambda h: 8, 'lv = n + 5 * p + 1')}


def lemma(t, fi, cls, beta):
    nm = fi['nm']
    h0 = bool(t['h0'])
    S0 = lbits(t['suf0'])
    X = fi['X']
    A = rest = None
    if cls in ('a', 'e'):
        Rinv, A, rest = inv_inc(X)
        R = Rinv if cls == 'a' else [('lit', True)] + Rinv
    elif cls == 'b':
        R = X
    elif cls == 'c':
        R = [('lit', beta)] + X
    else:
        R = [('lit', False)] + X
    Rx = expand(R, fi)
    atoms, split = make_atoms(Rx)
    items, tail = make_items(atoms)
    mode0 = 'Q' if cls in ('a', 'b') else 'O'
    flag0 = {'a': 'false', 'b': 'true'}.get(cls, 'flag')
    borrow0 = {'a': False, 'b': True, 'c': beta, 'd': True, 'e': False}[cls]
    st0 = dict(mode=mode0, flag=flag0, borrow=borrow0, k='0', p='p', d='d')
    steps, end, terms, chain = simulate(t, fi, items, tail, st0)
    stop = end[0] == 'stop'
    tag = cls + ('' if beta is None else ('1' if beta else '0'))
    name = f"cs_{nm}_{tag}"
    Rtxt = {'a': 'R', 'b': 'X', 'c': f'({lb(beta)} :: X)', 'd': '(false :: X)', 'e': '(true :: R)'}[cls]
    cin, ein_f, inrel = IN[cls]
    ein = ein_f(h0)
    args = '(n lv vv : Nat) (X : List Bool)' + (' (R : List Bool)' if cls in ('a', 'e') else '') + \
        (' (flag : Bool)' if cls in ('c', 'd', 'e') else '') + ' (p d D : Nat) (o : Out)'
    hyps = '(hT : vv + D = 2 ^ lv)' + (' (hXi : X = inc R)' if cls in ('a', 'e') else '') + \
        f' (hl : {inrel}) (hD : {cin} * D = d + {ein})'
    L = []
    L.append(f"theorem {name} {args}")
    L.append(f"    {hyps}")
    L.append(f"    (H : f_{nm} {S0} {lb(h0)} X lv vv = some o) :")
    L.append(f"    MapNext n o {Rtxt} .{mode0} {flag0} {lb(borrow0)} p d := by")
    L.append(f"  unfold f_{nm} at H")
    L.append(f"  rw [if_pos ⟨rfl, rfl⟩] at H")
    L.append(f"  split at H")
    L.append(f"  next {'r Y' if fi['has_r'] else 'Y'} hm =>")
    L.append(f"    have hX := {'matchRun_ok _ _ _ _ _ _ hm' if fi['has_r'] else 'stripL_ok _ _ _ hm'}")
    ind = '    '
    if fi['has_s']:
        L.append(f"    split at H")
        L.append(f"    next s Z hmc =>")
        L.append(f"      have hY := matchC_ok _ _ _ hmc")
        ind = '      '
    L.append(f"{ind}split at H")
    L.append(f"{ind}next hc =>")
    i2 = ind + '  '
    L.append(f"{i2}simp only [Option.some.injEq] at H; subst H")
    # R as an explicit list
    if cls in ('a', 'e'):
        rest_lits = [tk[1] for tk in rest if tk[0] == 'lit']
        assert rest[-1] == ('var', 'Y') and len(rest_lits) == len(rest) - 1, rest
        rtxt = f"{lbits(rest_lits)} ++ Y" if rest_lits else 'Y'
        L.append(f"{i2}have hR := inc_eq_rf ({A}) R ({rtxt}) (by rw [← hXi, hX] <;> rfl)")
        rws = ['hR']
    else:
        rws = ['hX']
    if fi['has_s']:
        rws.append('hY')
    rw_split = ''
    if split:
        b, c, f, bk = split
        rw_split = (f", show rf (2 * r + {c}) {lb(b)} = rf {f} {lb(b)} ++ (rf (2 * r) {lb(b)} ++ rf {bk} {lb(b)}) "
                    f"from rf_split3 r {f} {bk} {lb(b)}")
    P = render_items(items, tail, stop)
    Rbody = Rtxt if Rtxt in ('R', 'X') else Rtxt[1:-1]
    L.append(f"{i2}have hP : pairsOf ({Rbody}) = {P} := by")
    L.append(f"{i2}  rw [{', '.join(rws)}{rw_split}] <;> simp only [{PAIRS}]")
    # arithmetic
    blk = '(' + t['raw_V1'][:-len(' ++ z')] + ')'
    trues = re.findall(r'rf \(([^()]*)\) true', blk)
    split_v = t['raw_V0'] != 'v0'
    bit = 1 if t['raw_V0'].startswith('[true]') else 0
    v0e, l0e = ('(vv / 2)', '(lv - 1)') if split_v else ('vv', 'lv')
    Q = '2 ^ (2 * r)' if fi['has_r'] else '1'
    QI = '((2 ^ (2 * r) : Nat) : Int)' if fi['has_r'] else '1'
    V0I = '((vv / 2 : Nat) : Int)' if split_v else '(vv : Int)'
    rawW = f"{t['A']} * {v0e} + {t['A0']} * {Q} + {t['c0']} - ({t['A1']} * {Q} + {t['a1']})"
    LV1 = f"{blk}.length + ({l0e} + {t['dlen']})"
    VV1 = f"val {blk} + 2 ^ {blk}.length * W"
    if split_v:
        L.append(f"{i2}have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2")
    else:
        L.append(f"{i2}have hcg := hc")
    if t['bound'] and t['bound'][0] == 'pow':
        g = t['bound'][1]
        L.append(f"{i2}have hg : 2 ^ (2 * r + {g}) = {2 ** g} * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl")
    L.append(f"{i2}generalize hW : {rawW} = W")
    L.append(f"{i2}have fW : W + ({t['A1']} * {Q} + {t['a1']}) = {t['A']} * {v0e} + {t['A0']} * {Q} + {t['c0']} := by omega")
    for m in trues:
        L.append(f"{i2}have := val_replicate_true ({m}); have := two_le_pow2 ({m}) (by omega)")
    if stop:
        I, c, DELTA = end[1], end[2], end[3]
        key = f"(({VV1} : Nat) : Int) + (({DELTA} : Nat) : Int) = ((2 ^ ({LV1}) : Nat) : Int)"
    else:
        s1, (tcls, Rp), _ = end[1], end[2], end[3]
        cp, ep_f, _ = IN[tcls]
        ep = ep_f(bool(t['h1']))
        key = f"({cp} : Int) * (((2 ^ ({LV1}) : Nat) : Int) - (({VV1} : Nat) : Int) + 1) = (({s1['d']} : Nat) : Int) + {ep}"
    L.append(f"{i2}have key : {key} := by")
    k3 = i2 + '  '
    enames = []
    for n_, tm in enumerate(terms):
        fact, e = term_fact(tm)
        L.append(f"{k3}have := {fact}")
        L.append(f"{k3}have et{n_} : {e} := by omega")
        enames.append(f"et{n_}")
    for n_, m in enumerate(trues):
        L.append(f"{k3}have ev{n_} : ((val (rf ({m}) true) : Nat) : Int) = ((2 ^ ({m}) : Nat) : Int) - 1 := by omega")
        enames.append(f"ev{n_}")
    L.append(f"{k3}have eW : (W : Int) = {t['A']} * {V0I} + {t['A0']} * {QI} + {t['c0']} - ({t['A1']} * {QI} + {t['a1']}) := by omega")
    if split_v:
        L.append(f"{k3}have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - {bit} := by omega")
    else:
        L.append(f"{k3}have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega")
    L.append(f"{k3}have ed : (d : Int) = {cin} * (D : Int) - {ein} := by omega")
    enames += ['eW', 'eD', 'ed']
    if split_v:
        L.append(f"{k3}rw [Nat.sub_add_cancel hl1]")
    L.append(f"{k3}simp only [{VALS}] at *")
    L.append(f"{k3}simp only [{NATNORM}] at *")
    if fi['has_r']:
        L.append(f"{k3}generalize 2 ^ r = t at *")
    L.append(f"{k3}generalize 2 ^ lv = T at *")
    L.append(f"{k3}simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *")
    L.append(f"{k3}simp only [{', '.join(enames)}]")
    L.append(f"{k3}grind")
    rw_R = f"rw [{', '.join(rws)}] <;> simp only [{CANON}]"
    if stop:
        I = end[1]
        # the prefix: everything but Y
        Rlean = expand(R, fi)
        assert Rlean[-1] == ('var', 'Y')
        PRE = tok_text(Rlean[:-1])
        L.append(f"{i2}have hlv : {LV1} = n + 5 * ({I}) + 3 := by simp only [{LEN}]; omega")
        L.append(f"{i2}generalize {LV1} = lv1 at key hlv ⊢")
        L.append(f"{i2}generalize {VV1} = vv1 at key ⊢")
        L.append(f"{i2}right")
        L.append(f"{i2}refine ⟨{I}, {DELTA}, {PRE}, ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩")
        L.append(f"{i2}· rw [hP]")
        L += calc_lines(items, tail, True, st0, steps, i2 + '  ')
        L.append(f"{i2}· dsimp only; omega")
        L.append(f"{i2}· dsimp only; rw [← hlv]; omega")
        L.append(f"{i2}· {rw_R}")
        L.append(f"{i2}· simp only [{LEN}]; omega")
    else:
        s1, (tcls, Rp), rest_items = end[1], end[2], end[3]
        Rlean = expand(R, fi)
        npre = len(Rlean) - len(Rp)
        assert Rlean[npre:] == Rp, (Rlean, Rp)
        PRE = tok_text(Rlean[:npre])
        RPT = tok_text(Rp)
        P1 = s1['p']
        rel = {'a': f"= n + 5 * ({P1})", 'b': f"+ 1 = n + 5 * ({P1})"}.get(tcls, f"= n + 5 * ({P1}) + 1")
        L.append(f"{i2}have hm1 : 1 ≤ {VV1} := by")
        L.append(f"{i2}  simp only [{VALS}, {NATNORM}]; omega")
        L.append(f"{i2}have hlv : {LV1} {rel} := by simp only [{LEN}]; omega")
        L.append(f"{i2}generalize {LV1} = lv1 at key hlv ⊢")
        L.append(f"{i2}generalize {VV1} = vv1 at key hm1 ⊢")
        L.append(f"{i2}left")
        L.append(f"{i2}refine ⟨{RPT}, .{s1['mode']}, {s1['flag']}, {lb(s1['borrow'])}, {P1}, {s1['d']}, {PRE}, ?_, ?_, ?_, ?_, by omega, ?_⟩")
        S1tail = lbits(t['suf1'][1:])
        L.append(f"{i2}· refine ⟨{S1tail}, rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩")
        L.append(f"{i2}  dsimp only")
        L.append(f"{i2}  refine ⟨by omega, ?_⟩")
        if tcls == 'a':
            L.append(f"{i2}  left; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [{CANON}, inc_rf_true], by omega, by omega⟩")
        elif tcls == 'b':
            L.append(f"{i2}  right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩")
        elif tcls == 'c':
            L.append(f"{i2}  right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [{ITE}]; omega⟩")
        else:
            L.append(f"{i2}  right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [{ITE}]; omega⟩")
        L.append(f"{i2}· rw [hP]")
        L += calc_lines(items, tail, False, st0, steps, i2 + '  ')
        L.append(f"{i2}· {rw_R}")
        L.append(f"{i2}· simp only [{LEN}]; omega")
        L.append(f"{i2}· intro hd h0")
        for n_, (dp, pp, k, T_, lt) in enumerate(chain):
            prev = 'hd' if n_ == 0 else f'b{n_ - 1}'
            z = 'h0' if n_ == 0 else '(by intro h; omega)'
            L.append(f"{i2}  have b{n_} := step_lt ({dp}) ({T_}) ({k}) ({pp}) {prev} {z} ({lt})")
        L.append(f"{i2}  exact b{len(chain) - 1}")
    L.append(f"{ind}next => cases H")
    if fi['has_s']:
        L.append(f"    next => cases H")
    L.append(f"  next => cases H")
    L.append("")
    # the map side alone, for the converse: the walk over the family's pattern
    RPAT = tok_text(Rx)
    margs = ('(r : Nat) ' if fi['has_r'] else '') + ('(s : Nat) (Z : List Bool)' if fi['has_s'] else '(Y : List Bool)') + \
        (' (flag : Bool)' if cls in ('c', 'd', 'e') else '') + ' (p d : Nat)'
    if stop:
        TGT = f"some ({end[1]}, {lb(end[2])}, {end[3]})"
    else:
        s1, (tcls, Rp) = end[1], end[2]
        TGT = f"walkAux (pairsOf ({tok_text(Rp)})) .{s1['mode']} {s1['flag']} {lb(s1['borrow'])} 0 ({s1['p']}) ({s1['d']})"
    M_ = [f"theorem mp_{nm}_{tag} {margs} :",
          f"    walkAux (pairsOf ({RPAT})) .{mode0} {flag0} {lb(borrow0)} 0 p d = {TGT} := by"]
    if split:
        M_.append(f"  have hP : pairsOf ({RPAT}) = {P} := by")
        M_.append(f"    rw [{rw_split[2:]}] <;> simp only [{PAIRS}]")
    else:
        M_.append(f"  have hP : pairsOf ({RPAT}) = {P} := by simp only [{PAIRS}]")
    M_.append("  rw [hP]")
    M_ += calc_lines(items, tail, stop, st0, steps, '  ')
    M_.append("")
    L = M_ + L
    nargs = 9 + (cls == 'e')
    if cls == 'b':
        nargs = 8
    return name, nargs, "\n".join(L)


def classes(t):
    s = ''.join('1' if b else '0' for b in t['suf0'])[::-1]
    h = bool(t['h0'])
    if s == '1' and not h:
        return [('a', None)]
    if s == '001' and h:
        return [('b', None)]
    if s == '1001':
        return [('c', False), ('c', True)]
    if s == '0001':
        return [('d', None)] + ([('e', None)] if h else [])
    return []


def dispatcher(t, fi, made):
    nm = fi['nm']
    h0 = bool(t['h0'])
    def na():
        return f"(unfold f_{nm} at H; rw [if_neg (by decide)] at H; cases H)"
    def call(tag, hyps, nargs):
        nmx = f"cs_{nm}_{tag}"
        if nmx not in made:
            return na()
        return f"exact {nmx} {' '.join(['_'] * nargs)} {hyps} H"
    fixD = f"(by simp only [{ITE}] at hD; exact hD)"
    L = [f"theorem corr_{nm} : CorrStep f_{nm} := by",
         "  intro n S h X lv vv R mode flag borrow p d o hC H",
         "  obtain ⟨D, hT, hc⟩ := hC",
         "  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |",
         "    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩"]
    L.append(f"  · {call('a', 'hT hX hl hD', 9)}")
    L.append(f"  · {call('b', 'hT hl hD', 8)}")
    L.append("  · cases h <;> cases borrow")
    for hh in (False, True):
        for bb in (False, True):
            if hh == h0:
                L.append(f"    · {call('c' + ('1' if bb else '0'), 'hT hl ' + fixD, 9)}")
            else:
                L.append(f"    · {na()}")
    L.append("  · cases h")
    for hh in (False, True):
        if hh == h0:
            L.append(f"    · {call('d', 'hT hl ' + fixD, 9)}")
        else:
            L.append(f"    · {na()}")
    L.append(f"  · {call('e', 'hT hX hl hD', 10) if h0 else na()}")
    L.append("")
    return "\n".join(L)


HEAD = '''import WalkCorrKit

/-! Written by `py/gen_corr.py`; do not edit.  Correspondence lemmas of the steps GROUP with the closed map. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower step_lt termO_lt termQ_lt)

local notation "rf" => List.replicate

'''


def main():
    outdir = sys.argv[1]
    only = sys.argv[2:] if len(sys.argv) > 2 else None
    groups = {}
    for t in T:
        nm = t['name'][len('step_'):]
        g = nm.split('_')[0]
        groups.setdefault(g, []).append(t)
    mods = []
    for g, ts in groups.items():
        out = [HEAD.replace('GROUP', g)]
        for t in ts:
            fi = fam_info(t)
            if only and fi['nm'] not in only:
                continue
            made = set()
            for cls, beta in classes(t):
                try:
                    name, nargs, txt = lemma(t, fi, cls, beta)
                except Skip as e:
                    print(f"-- skip {fi['nm']} {cls} {beta}: {e}", file=sys.stderr)
                    continue
                made.add(name)
                out.append(txt)
            out.append(dispatcher(t, fi, made))
        out.append("end H49767\n")
        fn = os.path.join(outdir, f"WalkCorr_{g}.lean")
        open(fn, 'w').write("\n".join(out))
        mods.append(f"WalkCorr_{g}")
    print(' '.join(mods))


if __name__ == '__main__':
    main()
