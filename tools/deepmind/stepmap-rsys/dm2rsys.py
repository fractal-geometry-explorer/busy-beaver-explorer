#!/usr/bin/env python3
"""dm2rsys: translate a DeepMind segmented step map (stepMacro : SegMode -> List X -> List Y -> Option SegState,
plus helpers f : List X -> List Y -> SegState / Option SegState) into rsys/0.1 JSON, for tools/rsys absint.
Unsupported constructs raise Unsupported. usage: dm2rsys.py mNNN.lean MACHINE OUT.json"""
import re, sys, json
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "stepmap-nearmiss"))
import nmgen

class Unsupported(Exception): pass

def strip_parens(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        d = 0
        for i, c in enumerate(s):
            d += c in '([{⟨'; d -= c in ')]}⟩'
            if d == 0 and i < len(s) - 1: return s
        s = s[1:-1].strip()
    return s

class Conv:
    def __init__(self, src):
        lines = src[:src.index('partial def loop')].split('\n')
        self.defs = {d['name']: d for d in (nmgen.analyse(x) for x in nmgen.parse_defs(lines)) if d}
        self.tokens = {}
        for m in re.finditer(r'inductive (\w+) where\n((?:\s*\|.*\n)+)', src):
            for i, c in enumerate(re.findall(r'\|\s*(\w+)', m.group(2))):
                self.tokens[(m.group(1), c)] = i
        self.tok = {c: i for (t, c), i in self.tokens.items() if t != 'SegMode'}
        self.modes = [c for (t, c), i in sorted(self.tokens.items(), key=lambda x: x[1]) if t == 'SegMode']
        self.fresh = 0
        self.rules = []
        self.helpers = set()

    def newname(self, base='v'):
        self.fresh += 1; return '%s%d' % (base, self.fresh)

    def elem_pat(self, p, pops, guards, lets):
        p = strip_parens(p)
        m = re.match(r'^(\w+|_)\s*\+\s*(\d+)$', p)
        if m:
            v = self.newname(); pops.append(v); guards.append('%s >= %s' % (v, m.group(2)))
            if m.group(1) != '_': lets[m.group(1)] = '%s - %s' % (v, m.group(2))
            return
        if re.match(r'^\d+$', p): pops.append(int(p)); return
        if p.startswith('.') and p[1:] in self.tok: pops.append(self.tok[p[1:]]); return
        if re.match(r"^[a-zA-Z_][\w']*$", p):
            v = self.newname() if p == '_' else p.replace("'", 'q')
            pops.append(v); return
        raise Unsupported('element pattern ' + p)

    def list_pat(self, p):
        """-> (pops, guards, lets, tailname or None (must be empty) or '*')"""
        p = strip_parens(p)
        pops, guards, lets = [], [], {}
        if p == '[]': return pops, guards, lets, None
        if p.startswith('[') and p.endswith(']'):
            for e in nmgen.split_top(p[1:-1]): self.elem_pat(e, pops, guards, lets)
            return pops, guards, lets, None
        parts = nmgen.split_top(p, '::')
        for e in parts[:-1]: self.elem_pat(e, pops, guards, lets)
        t = parts[-1].strip()
        if t == '_': return pops, guards, lets, '*'
        if re.match(r"^[a-zA-Z][\w']*$", t): return pops, guards, lets, t.replace("'", 'q')
        if t == '[]': return pops, guards, lets, None
        raise Unsupported('list tail ' + t)

    def elem_expr(self, e, lets):
        e = strip_parens(e)
        if e.startswith('.') and e[1:] in self.tok: return str(self.tok[e[1:]])
        m = re.match(r"^([a-zA-Z][\w']*|\d+)(\s*\+\s*\d+)*$", e)
        if m:
            names = re.findall(r"[a-zA-Z][\w']*", e)
            out = e.replace("'", 'q')
            for n in names:
                nn = n.replace("'", 'q')
                if nn in lets: out = re.sub(r'\b%s\b' % nn, '(%s)' % lets[nn], out)
            return out
        raise Unsupported('element expr ' + e)

    def list_expr(self, e, tail, lets):
        """-> list of pushed exprs (top first); the stack below must be the pattern's tail."""
        e = strip_parens(e)
        if e == '[]':
            if tail is not None: raise Unsupported('drops a tail')
            return []
        if e.startswith('[') and e.endswith(']'):
            if tail is not None: raise Unsupported('drops a tail')
            return [self.elem_expr(x, lets) for x in nmgen.split_top(e[1:-1])]
        parts = nmgen.split_top(e, '::')
        t = parts[-1].strip().replace("'", 'q')
        if t != tail and not (t == '[]' and tail is None):
            raise Unsupported('tail %s vs %s' % (t, tail))
        return [self.elem_expr(x, lets) for x in parts[:-1]]

    def arm(self, mode, Lp, Rp, body, prefix_modes):
        Lpops, Lg, Llets, Lt = self.list_pat(Lp)
        Rpops, Rg, Rlets, Rt = self.list_pat(Rp)
        lets = dict(Llets); lets.update(Rlets)
        guards = Lg + Rg
        if Lt is None: guards.append('len(L) == 0')
        if Rt is None: guards.append('len(R) == 0')
        b = strip_parens(body)
        r = {'mode': mode, 'pop': {'L': Lpops, 'R': Rpops}}
        if guards: r['guard'] = ' and '.join(guards)
        if b == 'none':
            r['to'] = 'HALT'; return r
        if b.startswith('some '): b = strip_parens(b[5:])
        m = re.match(r'^(\w+)\s+(.*)$', b)
        if m and m.group(1) in self.defs:
            args = self.split_args(m.group(2))
            if len(args) != 2: raise Unsupported('helper arity')
            self.helpers.add(m.group(1))
            to, Le, Re = 'f_' + m.group(1), args[0], args[1]
        else:
            parts = nmgen.split_top(b)
            if len(parts) != 3 or not parts[0].startswith('.'): raise Unsupported('body ' + b)
            to, Le, Re = parts[0][1:], parts[1], parts[2]
        Lt2 = Lt if Lt not in ('*',) else None
        # '*' tail (wildcard): body may not mention it -> only allowed if body list is a pure push on the same tail
        r['push'] = {'L': self.list_expr(Le, Lt if Lt != '*' else '_', lets) if not (Lt == '*') else self._wild(Le, lets),
                     'R': self.list_expr(Re, Rt if Rt != '*' else '_', lets) if not (Rt == '*') else self._wild(Re, lets)}
        r['to'] = to
        return r

    def _wild(self, e, lets):
        raise Unsupported('wildcard tail used in body')

    def split_args(self, s):
        out, depth, cur = [], 0, ''
        for c in s:
            if c in '([{⟨': depth += 1
            if c in ')]}⟩': depth -= 1
            if c == ' ' and depth == 0:
                if cur: out.append(cur); cur = ''
                continue
            cur += c
        if cur: out.append(cur)
        return out

    def convert_def(self, d, modename):
        rules = []
        for pats, body in d['arms']:
            if len(body) != 1: raise Unsupported('multi-line body in ' + d['name'])
            ps = nmgen.split_top(pats)
            if modename is None:
                if len(ps) != 3: raise Unsupported('arity')
                mp = ps[0].strip()
                ms = self.modes if mp == '_' else [mp[1:]]
                for mm in ms:
                    rules.append(self.arm(mm, ps[1], ps[2], body[0], None))
            else:
                if len(ps) != 2: raise Unsupported('helper arity')
                rules.append(self.arm(modename, ps[0], ps[1], body[0], None))
        return rules

def convert(path, machine):
    src = open(path).read()
    c = Conv(src)
    sm = c.defs.get('stepMacro')
    if not sm or sm['matchstyle'] or len(sm.get('argtys', [])) != 3: raise Unsupported('stepMacro style')
    rules = c.convert_def(sm, None)
    done = set()
    while c.helpers - done:
        h = (c.helpers - done).pop(); done.add(h)
        d = c.defs[h]
        if d['matchstyle'] or len(d.get('argtys', [])) != 2: raise Unsupported('helper style ' + h)
        rules += c.convert_def(d, 'f_' + h)
    m = re.search(r'def s₀ : SegState := \((.*)\)\s*$', src, re.M)
    parts = nmgen.split_top(m.group(1))
    def lit(e):
        e = e.strip()
        if e == '[]': return []
        return [int(c.elem_expr(x, {})) for x in nmgen.split_top(e[1:-1])]
    modes = c.modes + ['f_' + h for h in sorted(c.helpers)]
    sysj = {'format': 'rsys/0.1', 'name': 'dm-segmented', 'machine': machine,
            'description': "DeepMind's segmented stepMacro (cryptids), translated by dm2rsys.py; L and R top first",
            'source': {'kind': 'deepmind', 'ref': path, 'level': 'kernel'},
            'counters': [], 'stacks': {'L': {'default': None}, 'R': {'default': None}},
            'modes': modes, 'init': {'mode': parts[0].strip()[1:], 'counters': {}, 'stacks': {'L': lit(parts[1]), 'R': lit(parts[2])}},
            'order': 'first', 'rules': rules}
    return sysj

if __name__ == '__main__':
    try:
        j = convert(sys.argv[1], sys.argv[2])
        json.dump(j, open(sys.argv[3], 'w'), indent=1)
        print('OK', len(j['rules']), 'rules')
    except Unsupported as e:
        print('UNSUPPORTED', e)
