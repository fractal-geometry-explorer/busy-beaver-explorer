"""Convert a counters-only rsys/0.1 file (no stacks, no transducers) into an isl model dict for hp.py.
Expressions become case splits: each value is a list of (condition, affine) pairs (min, max, nsub, if-else split).
Raises NotPresburger for x**y, x*y with both non-constant, // or % by a non-constant, bit/log2/v2."""
import ast, json, itertools

class NotPresburger(Exception): pass

def const_of(cases):
    if len(cases) == 1 and cases[0][0] == 'true':
        try: return int(eval(cases[0][1], {'__builtins__': {}}))
        except Exception: return None
    return None

def conj(a, b):
    if a == 'true': return b
    if b == 'true': return a
    return f'({a}) and ({b})'

def ex(n):
    """-> list of (cond, affine string)"""
    if isinstance(n, ast.Constant): return [('true', str(int(n.value)))]
    if isinstance(n, ast.Name): return [('true', n.id)]
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        return [(c, f'-({v})') for c, v in ex(n.operand)]
    if isinstance(n, ast.BinOp):
        A, B = ex(n.left), ex(n.right)
        out = []
        for (ca, va), (cb, vb) in itertools.product(A, B):
            c = conj(ca, cb)
            if isinstance(n.op, ast.Add): out.append((c, f'({va}) + ({vb})'))
            elif isinstance(n.op, ast.Sub): out.append((c, f'({va}) - ({vb})'))
            elif isinstance(n.op, ast.Mult):
                ka, kb = const_of([('true', va)]), const_of([('true', vb)])
                if ka is not None: out.append((c, f'{ka}*({vb})'))
                elif kb is not None: out.append((c, f'{kb}*({va})'))
                else: raise NotPresburger('product')
            elif isinstance(n.op, (ast.FloorDiv, ast.Mod)):
                kb = const_of([('true', vb)])
                if kb is None or kb <= 0: raise NotPresburger('div by non-constant')
                out.append((c, f'floor(({va})/{kb})' if isinstance(n.op, ast.FloorDiv) else f'(({va}) mod {kb})'))
            else: raise NotPresburger(type(n.op).__name__)
        return out
    if isinstance(n, ast.Call):
        f = n.func.id; args = [ex(a) for a in n.args]
        if f in ('min', 'max', 'nsub'):
            if f == 'nsub':
                a, b = args
                args = [[(c, f'({va}) - ({vb})') for (c0, va), (c1, vb) in itertools.product(a, b) for c in [conj(c0, c1)]], [('true', '0')]]
                f = 'max'
            out = []
            for combo in itertools.product(*args):
                cond = 'true'
                for c, _ in combo: cond = conj(cond, c)
                vals = [v for _, v in combo]
                for i, vi in enumerate(vals):   # vi is the min/max: strict before i, non-strict after (ties go to the first)
                    cc = cond
                    for j, vj in enumerate(vals):
                        if j == i: continue
                        op = ('<' if j < i else '<=') if f == 'min' else ('>' if j < i else '>=')
                        cc = conj(cc, f'({vi}) {op} ({vj})')
                    out.append((cc, vi))
            return out
        raise NotPresburger(f)
    if isinstance(n, ast.IfExp):
        c = bo(n.test)
        return [(conj(c, cc), v) for cc, v in ex(n.body)] + [(conj(f'not ({c})', cc), v) for cc, v in ex(n.orelse)]
    raise NotPresburger(ast.dump(n)[:60])

def bo(n):
    """-> isl boolean formula string"""
    if isinstance(n, ast.BoolOp):
        j = ' and ' if isinstance(n.op, ast.And) else ' or '
        return j.join(f'({bo(v)})' for v in n.values)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not): return f'not ({bo(n.operand)})'
    if isinstance(n, ast.Constant): return 'true' if n.value else 'false'
    if isinstance(n, ast.Compare):
        parts = []; left = n.left
        for op, right in zip(n.ops, n.comparators):
            if isinstance(op, (ast.In, ast.NotIn)):
                vals = [ex(e) for e in right.elts]
                s = ' or '.join(f'({cl}) and ({cr}) and ({vl}) = ({vr})' for v in vals for (cl, vl) in ex(left) for (cr, vr) in v)
                parts.append(f'({s})' if isinstance(op, ast.In) else f'not ({s})')
            else:
                sym = {ast.Eq: '=', ast.NotEq: '!=', ast.Lt: '<', ast.LtE: '<=', ast.Gt: '>', ast.GtE: '>='}[type(op)]
                s = ' or '.join(f'({cl}) and ({cr}) and ({vl}) {sym} ({vr})' for (cl, vl) in ex(left) for (cr, vr) in ex(right))
                parts.append(f'({s})')
            left = right
        return ' and '.join(parts)
    raise NotPresburger('bool ' + ast.dump(n)[:60])

def P(s): return ast.parse(s.replace('&&', ' and ').replace('||', ' or '), mode='eval').body

def convert(path):
    d = json.load(open(path))
    if d.get('stacks'): raise NotPresburger('has stacks')
    if d.get('transducers'): raise NotPresburger('transducers')
    mc = d.get('mode_counters') or {m: d['counters'] for m in d['modes']}
    dims = lambda m: ','.join(mc[m])
    rel, halt, gap = [], [], []
    earlier = {}
    for r in d['rules']:
        m = r['mode']; prev = earlier.setdefault(m, [])
        if r.get('pop') or r.get('push') or r.get('transduce'): raise NotPresburger('stack rule')
        g = bo(P(r['guard'])) if r.get('guard') else 'true'
        lets = r.get('let') or {}
        if lets: raise NotPresburger('let (not handled yet)')
        dom = g if not prev else conj(g, ' and '.join(f'not ({p})' for p in prev))
        prev.append(g)
        to = r['to']
        if to in ('HALT', 'GAP'):
            (halt if to == 'HALT' else gap).append(f'{m}[{dims(m)}] : {dom} and {" and ".join(f"{v} >= 0" for v in mc[m])}')
            continue
        st = r.get('set') or {}
        outs = []
        for i, v in enumerate(mc[to]):
            e = st.get(v, v)
            outs.append(ex(P(str(e))))
        tgt = [f'o{i}' for i in range(len(mc[to]))]
        for combo in itertools.product(*outs):
            c = dom
            for cc, _ in combo: c = conj(c, cc)
            eqs = ' and '.join(f'o{i} = {val}' for i, (_, val) in enumerate(combo))
            rel.append(f'{m}[{dims(m)}] -> {to}[{",".join(tgt)}] : {c}' + (f' and {eqs}' if eqs else ''))
    init = d['init']
    st = '{ %s[%s] }' % (init['mode'], ','.join(str(init['counters'].get(v, 0)) for v in mc[init['mode']]))
    uni = '{ ' + '; '.join(f'{m}[{dims(m)}] : ' + (' and '.join(f'{v} >= 0' for v in mc[m]) or 'true') for m in d['modes']) + ' }'
    return dict(name=d['machine'] or d['name'], lean=d['source'].get('ref', ''), rel='{ ' + '; '.join(rel) + ' }',
                halt='{ ' + '; '.join(halt) + ' }', universe=uni, start=st, gapdecl='{ ' + '; '.join(gap) + ' }', src=path)

if __name__ == '__main__':
    import sys, glob, os, islpy as isl
    from allmodels import _LM
    for p in sorted(glob.glob(os.path.join(_LM, '*.json'))):
        try:
            M = convert(p)
            R = isl.UnionMap(M['rel']).intersect_domain(isl.UnionSet(M['universe']))
            print('OK ', p.split('/')[-1], 'single-valued', R.is_single_valued())
        except NotPresburger as e: print('NP ', p.split('/')[-1], e)
        except Exception as e: print('ERR', p.split('/')[-1], repr(e)[:150])
