"""cycle_lean.py [OUT] : write lean/Cycle.lean, one cycle of the steady regime as a kernel-checked theorem.

The bulk of the tape is an opaque token list `tT js`.  A symbolic run of the machine treats it as one block: when the
head meets it in the standard phase (`011 A>` moving right, `A` moving left) the sweep lemmas of Macro.lean
(rsweep, lsweep) cross it, and `010 W = T 010` (wt) puts it back in token form; everything else is a concrete segment,
proved by `rfl` with the block as a variable tape.  The run stops at the target configuration
GL A> t_2^3 (tokens js) t_5^3 t_2, started from GL A> t_2^3 t_5 (tokens js) t_2.
"""
import os
import sys

MACHINE = "1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA"
T = {}
for _i, _g in enumerate(MACHINE.split('_')):
    for _b in range(2):
        _x = _g[3 * _b:3 * _b + 3]
        T[(_i, _b)] = None if _x[2] == '-' else (int(_x[0]), 1 if _x[1] == 'R' else -1, ord(_x[2]) - 65)
S = 'ABCDEF'
GL = '10111110111110101010101010111011'
def t(j): return '01' * (3 * j + 2) + '0'
def B(x): return [int(c) for c in x]
PAD = 60

def symrun(left, rb, ra, tleft, trb, tra, maxn=100000):
    items = [0] * PAD + B(left) + B(rb) + [('T',)] + B(ra) + [0] * PAD
    h = PAD + len(left); s = 0
    tgt = [0] * PAD + B(tleft) + B(trb) + [('T',)] + B(tra)
    def strip(it):
        i = 0
        while not isinstance(it[i], tuple) and it[i] == 0: i += 1
        j = len(it)
        while not isinstance(it[j - 1], tuple) and it[j - 1] == 0: j -= 1
        return it[i:j], i
    tn, _ = strip(tgt)
    ops = []  # ('seg', n, startcfg, endcfg, endform) ; ('rs',) ; ('ls',) ; ('wt', cfg_before, cfg_after)
    segstart = (list(items), h, s, 'n'); segn = 0; n = 0
    while True:
        it = items[h]; assert not isinstance(it, tuple)
        tr = T[(s, it)]
        if tr is None: raise Exception('HALT')
        w, d, s2 = tr; items[h] = w; h2 = h + d; n += 1; segn += 1
        assert 5 < h2 < len(items) - 5, 'too close to pad edge'
        nxt = items[h2]
        if isinstance(nxt, tuple):
            if d == 1 and nxt == ('T',) and s2 == 0 and items[h - 2:h + 1] == [0, 1, 1]:
                ops.append(('seg', segn, segstart, (list(items), h2, s2, 'n')))
                items[h - 2:h2 + 1] = [('V',), 0, 1, 1]; h = h2 + 1; s = s2
                ops.append(('rs',)); segn = 0; segstart = (list(items), h, s, 'n')
            elif d == -1 and nxt == ('V',) and s2 == 0:
                ops.append(('seg', segn, segstart, (list(items), h2, s2, 'l')))
                items[h2] = ('W',); h = h2 - 1; s = s2
                ops.append(('ls',)); segn = 0; segstart = (list(items), h, s, 'l')
            else:
                raise Exception('stuck at block')
        else:
            h = h2; s = s2
        if ('W',) in items:
            i = items.index(('W',))
            if items[i - 3:i] == [0, 1, 0] and not (i - 3 <= h <= i):
                if segn > 0:
                    ops.append(('seg', segn, segstart, (list(items), h, s, 'n'))); segn = 0
                before = (list(items), h, s, 'n')
                items[i - 3:i + 1] = [('T',), 0, 1, 0]
                ops.append(('wt', before, (list(items), h, s, 'n'))); segstart = (list(items), h, s, 'n')
        if s == 0 and ('W',) not in items and ('V',) not in items and segn > 0:
            cur, ci = strip(items)
            if cur == tn and h - ci == len(tleft) and items.index(('T',)) - ci == len(tleft) + len(trb):
                ops.append(('seg', segn, segstart, (list(items), h, s, 'n')))
                return ops, n, (list(items), h, s)
        if n > maxn: raise Exception('too long')

def bl(xs): return '[' + ', '.join('true' if x else 'false' for x in xs) + ']'
BLK = {'T': 'tT js', 'V': 'tV js', 'W': 'tW js'}

def stream(items, i, step, var=None):
    """stream starting at index i going in direction step; returns (concrete list, block-or-None, rest expr)"""
    lc = []
    while 0 <= i < len(items):
        x = items[i]
        if isinstance(x, tuple):
            # rest after block
            rest, _, _ = stream_full(items, i + step, step)
            return lc, x[0], rest
        lc.append(x); i += step
    return lc, None, 'blank'

def stream_full(items, i, step):
    lc, blk, rest = stream(items, i, step)
    if blk is None:
        return 'app %s blank' % bl(lc), lc, None
    return 'app %s (app (%s) (%s))' % (bl(lc), BLK[blk], rest), lc, blk

def cfg_expr(c):
    items, h, s, form = c
    if form == 'n':
        L, _, _ = stream_full(items, h - 1, -1)
        R, _, _ = stream_full(items, h, 1)
        return '(⟨%s, %s, .%s⟩ : Config)' % (L, R, S[s])
    else:
        L, _, _ = stream_full(items, h, -1)
        R, _, _ = stream_full(items, h + 1, 1)
        return '(lcfg (%s) (%s) .%s : Config)' % (L, R, S[s])

def seg_lemma(name, n, c1, c2):
    """∀ X Y over the block-and-beyond parts"""
    def sides(c):
        items, h, s, form = c
        if form == 'n': li, ri = h - 1, h
        else: li, ri = h, h + 1
        llc, lblk, _ = stream(items, li, -1)
        rlc, rblk, _ = stream(items, ri, 1)
        return llc, lblk, rlc, rblk, form, s
    a = sides(c1); b = sides(c2)
    assert (a[1] is None) == (b[1] is None) and (a[3] is None) == (b[3] is None)
    vars_ = []
    def side(lc, blk, v):
        if blk is None: return 'app %s blank' % bl(lc)
        if v not in vars_: vars_.append(v)
        return 'app %s %s' % (bl(lc), v)
    def mk(x):
        llc, lblk, rlc, rblk, form, s = x
        Ls = side(llc, lblk, 'X'); Rs = side(rlc, rblk, 'Y')
        if form == 'n': return '(⟨%s, %s, .%s⟩ : Config)' % (Ls, Rs, S[s])
        return '(lcfg (%s) (%s) .%s : Config)' % (Ls, Rs, S[s])
    e1 = mk(a); e2 = mk(b)
    binders = ' '.join('(%s : Tape)' % v for v in vars_)
    args = vars_
    return ('theorem %s %s :\n    steps %d %s\n      = some %s := rfl\n' % (name, binders, n, e1, e2)), args

def blockargs(c, args):
    """the actual X / Y for a segment instance"""
    items, h, s, form = c
    if form == 'n': li, ri = h - 1, h
    else: li, ri = h, h + 1
    out = []
    for v in args:
        if v == 'X':
            lc, blk, rest = stream(items, li, -1)
            out.append('(app (%s) (%s))' % (BLK[blk], rest))
        else:
            lc, blk, rest = stream(items, ri, 1)
            out.append('(app (%s) (%s))' % (BLK[blk], rest))
    return ' '.join(out)

def any_bulk(lines, nconc):
    """from the theorem for a list of tokens (its comment, statement and proof) the one for any bulk that three round trips
    turn from S0 into S1, S2 and S3, and the first as a special case"""
    comment, statement, proof = lines[0], lines[1], lines[2:]
    before, after = statement.split('\n      = some ')
    config = before.split('js)) ', 1)[1]
    after = after[:-len(' := by')]
    trips = range(3)
    out = ['/-- The same cycle for any bulk `S0`: `Vi` is the bulk after the sweep to the right in round trip `i`, `Wi` after the\n'
           'sweep back, and `S(i+1)` the bulk seen three cells further to the left. -/',
           'theorem cycle_pass {%s : List Bool} {%s : Nat}' % (
               ' '.join('S%d V%d W%d' % (i, i, i) for i in trips) + ' S3', ' '.join('n%d m%d' % (i, i) for i in trips))]
    for i in trips:
        out.append('    (r%d : ∀ L R : Tape, steps n%d ⟨app [true, true, false] L, app S%d R, .A⟩\n'
                   '      = some ⟨app [true, true, false] (app V%d L), R, .A⟩)\n'
                   '    (l%d : ∀ L R : Tape, steps m%d (lcfg (app V%d L) R .A) = some (lcfg L (app W%d R) .A))\n'
                   '    (w%d : ∀ R : Tape, app [false, true, false] (app W%d R) = app S%d (app [false, true, false] R))%s' % (
                       (i,) * 10 + (i + 1, ' :' if i == 2 else '')))
    out.append('    steps (%d + (n0 + m0 + n1 + m1 + n2 + m2)) %s\n      = some %s := by' % (
        nconc, config.replace('tT js', 'S0'), after.replace('tT js', 'S3')))
    i = 0
    for line in proof:
        turn = '← wt js' in line
        for a, b in (('rsweep js', 'r%d' % i), ('lsweep js', 'l%d' % i), ('wt js', 'w%d' % i), ('tV js', 'V%d' % i),
                     ('tW js', 'W%d' % i), ('tT js', 'S%d' % (i + turn))):
            line = line.replace(a, b)
        i += turn
        out.append(line)
    return out + ['', comment, statement[:-len(' by')], '  steps_congr trans (by omega)',
                  '    (cycle_pass (rsweep js) (lsweep js) (wt js) (rsweep js) (lsweep js) (wt js) (rsweep js) (lsweep js) (wt js))']


def main(out):
    left = GL; rb = t(0) * 3 + t(1); ra = t(0)
    ops, n, fin = symrun(left, rb, ra, GL, t(0) * 3, t(1) * 3 + t(0))
    L = []
    L.append('import Macro\n')
    L.append('/-! Generated by `py/cycle_lean.py`; do not edit by hand.\n\n'
             'One cycle of the steady regime of 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA (three round trips): the left\n'
             'end eats the token `t_5` in front of the bulk and the right end appends three, whatever the bulk is, as long as\n'
             'each sweep crosses it in state `A`: `cycle_pass` for any such bulk, `cycle` for a list `js` of tokens.  The\n'
             'concrete pieces near the two ends are `rfl` computations in which the bulk is a variable tape. -/\n')
    L.append('set_option maxRecDepth 100000\n\nnamespace H124153\n\nopen TM\n')
    L.append('theorem app_zeros (w : List Bool) (n : Nat) : app (w ++ List.replicate n false) blank = app w blank := by\n'
             '  rw [← app_app]; congr 1; exact app_zeros_blank _ (by induction n <;> simp_all [List.replicate_succ])\n')
    segs = [o for o in ops if o[0] == 'seg']
    k = 0; names = []
    for o in ops:
        if o[0] == 'seg':
            txt, args = seg_lemma('cyc_seg%d' % k, o[1], o[2], o[3])
            L.append(txt); names.append(('cyc_seg%d' % k, args)); k += 1
    # main theorem
    nconc = sum(o[1] for o in ops if o[0] == 'seg')
    nrs = sum(1 for o in ops if o[0] == 'rs'); nls = sum(1 for o in ops if o[0] == 'ls')
    start = ops[0][2]; startc = cfg_expr(start); finc = cfg_expr(fin + ('n',))
    GLrev = bl(B(GL)[::-1])
    stmt_l = '(⟨app %s blank, app (tT [0, 0, 0, 1]) (app (tT js) (app (tT [0]) blank)), .A⟩ : Config)' % (GLrev,)
    stmt_r = '(⟨app %s blank, app (tT [0, 0, 0]) (app (tT js) (app (tT [1, 1, 1, 0]) blank)), .A⟩ : Config)' % (GLrev,)
    lit = lambda x: bl(B(x))
    first_line = len(L)
    L.append('/-- One cycle of the steady regime: `GL A> t_2^3 t_5 (tokens js) t_2` reaches `GL A> t_2^3 (tokens js) t_5^3 t_2` in\n'
             '`%d + %d (rcost js + lcost js)` steps, for every list `js` (the tokens `t_(3j+2)`). -/' % (nconc, nrs))
    assert nrs == nls == 3
    L.append('theorem cycle (js : List Nat) :\n    steps (%d + 3 * (rcost js + lcost js)) %s\n      = some %s := by' % (nconc, stmt_l, stmt_r))
    # conversion of start
    items, h, s, _ = start
    llc, _, _ = stream(items, h - 1, -1)
    nz_l = len(llc) - len(B(GL))
    rlc, blk, rest = stream(items, h, 1)
    # right rest after block: t2 + zeros
    L.append('  have e0 : %s = %s := by' % (stmt_l, startc))
    L.append('    rw [show tT [0, 0, 0, 1] = %s from rfl, show tT [0] = %s from rfl]' % (lit(t(0)*3+t(1)), lit(t(0))))
    L.append('    rw [show (%s : List Bool) = %s ++ List.replicate %d false from rfl, app_zeros]' % (bl(llc), GLrev, nz_l))
    nzr = len(B(t(0)) + [0]*0)
    rr = [x for x in items[items.index(('T',))+1:]]
    L.append('    rw [show (%s : List Bool) = %s ++ List.replicate %d false from rfl, app_zeros]' % (bl(rr), bl(B(t(0))), len(rr) - len(B(t(0)))))
    L.append('  rw [e0]')
    # chain
    acc = None; k = 0; first = True; total_terms = []
    for o in ops:
        if o[0] == 'seg':
            name, args = names[k]; k += 1
            inst = '%s %s' % (name, blockargs(o[2], args))
            L.append('  have h%d : steps %d %s = some %s := %s' % (k, o[1], cfg_expr(o[2]), cfg_expr(o[3]), inst))
            cur = 'h%d' % k; total_terms.append(str(o[1])); prev = o[3]
        elif o[0] == 'rs':
            # instantiate rsweep: L = left after 011, R = right after block
            pass
        if o[0] in ('seg',):
            if acc is None: L.append('  have acc := %s' % cur); acc = 'acc'
            else: L.append('  have acc := steps_seq trans acc %s' % cur)
        elif o[0] == 'rs':
            items, h, s, form = prev
            Lx = stream_full(items, h - 4, -1)[0]; Rx = stream_full(items, h + 1, 1)[0]
            L.append('  have acc := steps_seq trans acc (rsweep js (%s) (%s))' % (Lx, Rx)); total_terms.append('rcost js')
        elif o[0] == 'ls':
            items, h, s, form = prev
            Lx = stream_full(items, h - 1, -1)[0]; Rx = stream_full(items, h + 1, 1)[0]
            L.append('  have acc := steps_seq trans acc (lsweep js (%s) (%s))' % (Lx, Rx)); total_terms.append('lcost js')
        elif o[0] == 'wt':
            items, h, s, form = o[1]
            i = items.index(('W',))
            Rrest = stream_full(items, i + 1, 1)[0]
            items2, h2_, s2_, _ = o[2]
            j = items2.index(('T',))
            rcp = [x for x in items2[h2_:j]]
            Lx = stream_full(items2, h2_ - 1, -1)[0]
            mid = '(⟨%s, app %s (app (tT js) (app [false, true, false] (%s))), .%s⟩ : Config)' % (Lx, bl(rcp), Rrest, S[s2_])
            L.append('  rw [show %s = %s by rw [show %s = %s from rfl, ← wt js (%s)]; rfl] at acc' % (cfg_expr(o[1]), cfg_expr(o[2]), cfg_expr(o[2]), mid, Rrest))
    # final conversion
    items, h, s = fin
    llc, _, _ = stream(items, h - 1, -1)
    rr = items[items.index(('T',))+1:]
    L.append('  have ef : %s = %s := by' % (finc, stmt_r))
    L.append('    rw [show tT [0, 0, 0] = %s from rfl, show tT [1, 1, 1, 0] = %s from rfl]' % (lit(t(0)*3), lit(t(1)*3+t(0))))
    L.append('    rw [show (%s : List Bool) = %s ++ List.replicate %d false from rfl, app_zeros]' % (bl(llc), GLrev, len(llc) - len(B(GL))))
    L.append('    rw [show (%s : List Bool) = %s ++ List.replicate %d false from rfl, app_zeros]' % (bl(rr), bl(B(t(1)*3+t(0))), len(rr) - len(B(t(1)*3+t(0)))))
    L.append('  rw [ef] at acc')
    L.append('  exact steps_congr trans (by omega) acc')
    L[first_line:] = any_bulk(L[first_line:], nconc)
    L.append('\nend H124153\n')
    open(out, 'w').write('\n'.join(L))
    print('segments', len(names), 'concrete steps', nconc)

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, '..', 'lean', 'Cycle.lean'))
