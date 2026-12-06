"""Convert a DeepMind-style Lean `next` (clauses `| .Ctor pats => some (.Ctor exprs)` / `=> none`, first match wins)
into an hpre model: isl relation (earlier clauses subtracted), halt set (= none clauses), universe, start, and a
Python stepper that evaluates the same clauses directly."""
import re, sys, islpy as isl

def parse(path):
    src = open(path).read()
    ind = re.search(r'inductive State where(.*?)deriving|inductive State where(.*?)\n\n', src, re.S)
    body = ind.group(1) or ind.group(2)
    ctors = {}
    for m in re.finditer(r'\|\s*(\w+)\s*\(([^)]*)\)', body):
        ctors[m.group(1)] = len(m.group(2).split(':')[0].split())
    for m in re.finditer(r'\|\s*(\w+)\s*\n', body):
        ctors.setdefault(m.group(1), 0)
    st = re.search(r'def start : State := \.(\w+)((?:\s+\d+)*)', src)
    start = (st.group(1), tuple(int(x) for x in st.group(2).split()))
    nx = re.search(r'def next : State → Option State\n(.*?)\n\n', src, re.S).group(1)
    clauses = []
    for line in nx.split('\n'):
        line = line.strip()
        if not line.startswith('|'): raise ValueError('unsupported line: ' + line)
        m = re.match(r'\|\s*\.(\w+)\s*(.*?)\s*=>\s*(.*)$', line)
        ctor, pats, rhs = m.group(1), m.group(2), m.group(3)
        pl = re.findall(r'\(\s*\w+\s*\+\s*\d+\s*\)|\w+', pats)
        assert len(pl) == ctors[ctor], (line, pl)
        if rhs == 'none': out = None
        else:
            mm = re.match(r'some \(\.(\w+)\s*(.*)\)$', rhs)
            args = re.findall(r'\([^()]*\)|[^\s()]+', mm.group(2))
            out = (mm.group(1), [a.strip('()') for a in args])
            assert len(out[1]) == ctors[out[0]], line
        clauses.append((ctor, pl, out))
    return ctors, start, clauses

def pat_cons(p, x):
    if p == '_': return [], None
    if re.fullmatch(r'\d+', p): return [f'{x} = {p}'], None
    m = re.fullmatch(r'\(\s*(\w+)\s*\+\s*(\d+)\s*\)', p)
    if m: return [f'{x} >= {m.group(2)}'], (m.group(1), f'({x} - {m.group(2)})')
    return [], (p, x)

def subst(e, env):
    return re.sub(r'[A-Za-z_]\w*', lambda m: env[m.group(0)] if m.group(0) in env else m.group(0), e)

def model(path, name):
    ctors, start, clauses = parse(path)
    U = '{ ' + '; '.join(f'{c}[{",".join(f"x{i}" for i in range(d))}] : ' + (' and '.join(f'x{i} >= 0' for i in range(d)) or 'true')
                         for c, d in ctors.items()) + ' }'
    rel = isl.UnionMap('{ }'); seen = isl.UnionSet('{ }'); halt = isl.UnionSet('{ }')
    for ctor, pl, out in clauses:
        d = ctors[ctor]; xs = [f'x{i}' for i in range(d)]
        cons, env = [], {}
        for p, x in zip(pl, xs):
            c, b = pat_cons(p, x); cons += c
            if b: env[b[0]] = b[1]
        dom = isl.UnionSet('{ %s[%s] : %s }' % (ctor, ','.join(xs), ' and '.join(cons + [f'{x} >= 0' for x in xs])))
        dom_new = dom.subtract(seen)
        if out is None: halt = halt.union(dom_new)
        else:
            oc, ex = out
            ys = [subst(e, env) for e in ex]
            r = isl.UnionMap('{ %s[%s] -> %s[%s] : %s }' % (ctor, ','.join(xs), oc, ','.join(ys), ' and '.join(cons) or 'true'))
            rel = rel.union(r.intersect_domain(dom_new))
        seen = seen.union(dom)
    def py(s):
        ctor, v = s
        for c, pl, out in clauses:
            if c != ctor: continue
            env = {}; ok = True
            for p, x in zip(pl, v):
                if p == '_': continue
                if p.isdigit():
                    if x != int(p): ok = False; break
                    continue
                m = re.fullmatch(r'\(\s*(\w+)\s*\+\s*(\d+)\s*\)', p)
                if m:
                    if x < int(m.group(2)): ok = False; break
                    env[m.group(1)] = x - int(m.group(2))
                else: env[p] = x
            if not ok: continue
            if out is None: return None
            return (out[0], tuple(eval(e, {}, env) for e in out[1]))
        return 'undef'
    st = '{ %s[%s] }' % (start[0], ','.join(map(str, start[1])))
    return dict(name=name, lean=path.split('holdouts/')[-1] + ' next (parsed)', py=py, rel=str(rel.coalesce()),
                halt=str(halt.coalesce()), universe=U, start=st, start_py=start)

if __name__ == '__main__':
    M = model(sys.argv[1], sys.argv[2])
    print(M['universe']); print(M['rel'][:600]); print('HALT', M['halt']); print(M['start'])
    s = M['start_py']
    for i in range(30):
        print(s, end=' '); s = M['py'](s)
        if s is None or s == 'undef': print(s); break
