#!/usr/bin/env python3
"""nmgen: add a near-miss measure to a DeepMind segmented step-map runner (mNNN.lean of dm-segmented-stepmaps-deep).

For every top-level arm `| PATS => none` of a definition, a relaxed copy of the arm is generated: each numeric
literal n becomes a variable v with cost |v - n|, each `x + c` becomes v with cost c - v (truncated), each `[]`
becomes a list l with cost l.length. The cost is 0 exactly on the halting arm's pattern (a halt, if first-match
order lets the arm fire), and small when the state is a few units away from it. Arms that are pure wildcards
(halting = "no earlier arm matched") have no relaxation and are skipped. Definitions whose arm bodies are direct
calls of such functions propagate the measure (exact patterns, first-match order kept). nm(s) = min over all.
The runner `main N` iterates stepMacro N times (or to a halt) and prints JSON: a histogram of nm per binary octave (floor log2) of
the step index, the first step at which each small value is reached, and the halting step if any."""
import re, sys

BIG = 'NMBIG'

def split_top(s, sep=','):
    out, depth, cur = [], 0, ''
    i = 0
    while i < len(s):
        c = s[i]
        if c in '([{⟨': depth += 1
        elif c in ')]}⟩': depth -= 1
        if depth == 0 and s.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += c; i += 1
    out.append(cur)
    return [x.strip() for x in out]

def parse_defs(lines):
    defs = []
    i = 0
    while i < len(lines):
        l = lines[i]
        m = re.match(r'^(?:partial |private )?def (\S+)', l)
        if not m:
            i += 1; continue
        j = i + 1
        while j < len(lines) and (lines[j].strip() == '' or lines[j].startswith((' ', '\t', '|'))):
            j += 1
        defs.append(dict(name=m.group(1), start=i, end=j, lines=lines[i:j]))
        i = j
    return defs

def analyse(d):
    """header lines (up to the first arm), arms [(pats, body_lines)], arm indent."""
    L = d['lines']
    k = 0
    while k < len(L) and not re.match(r'^\s*\| ', L[k]):
        k += 1
    head = L[:k]
    if not head or k == len(L):
        return None
    indent = len(L[k]) - len(L[k].lstrip())
    arms, cur = [], None
    for l in L[k:]:
        if l.strip() == '':
            continue
        ind = len(l) - len(l.lstrip())
        if ind == indent and l.lstrip().startswith('| '):
            body = l.lstrip()[2:]
            parts = split_top(body, ' => ')
            if len(parts) < 2:
                return None
            cur = [parts[0], [' => '.join(parts[1:])]]
            arms.append(cur)
        elif ind > indent and cur is not None:
            cur[1].append(l)
        else:
            break    # termination_by etc.
    d['head'], d['arms'], d['indent'] = head, arms, indent
    sig = ' '.join(h.strip() for h in head)
    d['matchstyle'] = ' with' in head[-1] and 'match' in head[-1]
    if d['matchstyle']:
        h = ' '.join(x.strip() for x in head[:-1])
        m = re.match(r'^(?:partial |private )?def \S+\s*(.*?)\s*:\s*(Option [^:]*?|[^:]*?)\s*:=\s*$', h)
        if not m: return None
        d['binders'], d['ret'] = m.group(1), m.group(2)
        d['matchline'] = head[-1]
    else:
        m = re.match(r'^(?:partial |private )?def \S+\s*:\s*(.*)$', sig)
        if not m: return None
        tys = split_top(m.group(1), '→')
        d['argtys'], d['ret'] = tys[:-1], tys[-1]
    return d

def relax(p):
    """relaxed pattern text and list of cost terms, or None if nothing to relax."""
    costs, n, vals = [], [0], []
    def fresh():
        n[0] += 1; return 'nmv%d' % n[0]
    def plus(m):
        v = fresh(); costs.append('(%s - %s)' % (m.group(2), v)); vals.append(v); return v
    p = re.sub(r'\b(\w+|_)\s*\+\s*(\d+)\b', plus, p)
    def lit(m):
        v = fresh(); costs.append('(NMDist.d %s %s)' % (v, m.group(0))); vals.append('(NMDist.v %s)' % v); return v
    p = re.sub(r'(?<![\w.₀-₉\'])\d+(?![\w])', lambda m: lit(m) if not m.group(0).startswith('nmv') else m.group(0), p)
    def empty(m):
        v = fresh(); costs.append('%s.length' % v); vals.append('%s.length' % v); return v
    p = re.sub(r'\[\s*\]', empty, p)
    if not costs:
        return None
    return p, costs, vals

def call_of(body, H):
    b = body.strip()
    while b.startswith('(') and b.endswith(')'):
        b = b[1:-1].strip()
    m = re.match(r'^([\w.\'₀-₉]+)\s+(.*)$', b)
    if m and m.group(1) in H:
        return m.group(1), m.group(2)
    return None

def gen(src, drop=set()):
    lines = src.split('\n')
    defs = [analyse(d) for d in parse_defs(lines)]
    defs = [d for d in defs if d]
    byname = {d['name']: d for d in defs}
    # halting functions: an arm whose body is exactly none
    H = set()
    for d in defs:
        if any(len(b) == 1 and b[0].strip() == 'none' for _, b in d['arms']):
            H.add(d['name'])
    changed = True
    while changed:
        changed = False
        for d in defs:
            if d['name'] in H: continue
            if any(len(b) == 1 and call_of(b[0], H) for _, b in d['arms']):
                H.add(d['name']); changed = True
    out, rel_count, info = [], 0, {}
    out.append('\nabbrev NMBIG : ℕ := 1000000000000000000\n')
    out.append('class NMDist (α : Type) where\n  d : α → ℕ → ℕ\n  v : α → ℕ\n')
    out.append('instance : NMDist ℕ := ⟨fun v n => if v ≥ n then v - n else n - v, fun v => v⟩\n')
    out.append('instance {k : ℕ} : NMDist (Fin k) := ⟨fun v n => if v.val ≥ n then v.val - n else n - v.val, fun v => v.val⟩\n')
    out.append('def nmMin (a b : ℕ × List ℕ) : ℕ × List ℕ := if b.1 < a.1 then b else a\n')
    rel = {}   # fname -> list of relaxed function names
    for d in defs:
        if d['name'] not in H: continue
        nm = d['name'].replace('.', '_')
        for ai, (pats, body) in enumerate(d['arms']):
            if not (len(body) == 1 and body[0].strip() == 'none'): continue
            fn = 'nmR_%s_%d' % (nm, ai)
            if fn in drop: continue
            r = relax(pats)
            if r is None: continue
            rp, costs, vals = r
            arity = len(split_top(pats))
            ind = ' ' * d['indent']
            wild = ', '.join(['_'] * arity)
            if d['matchstyle']:
                hdr = 'def %s %s : ℕ × List ℕ :=\n%s\n' % (fn, d['binders'], d['matchline'])
            else:
                hdr = 'def %s : %s → ℕ × List ℕ\n' % (fn, ' → '.join(d['argtys']))
            arms = '%s| %s => (%s, [%d, %s])\n' % (ind, rp, ' + '.join(costs), rel_count, ', '.join(vals))
            if fn + '#nowild' not in drop:
                arms += '%s| %s => (NMBIG, [])\n' % (ind, wild)
            out.append(hdr + arms)
            rel.setdefault(d['name'], []).append(fn); rel_count += 1
    # mutual block: nm_f = min of relaxed arms and propagation
    mut = []
    for d in defs:
        if d['name'] not in H: continue
        nm = d['name'].replace('.', '_')
        ind = ' ' * d['indent']
        if d['matchstyle']:
            binders = d['binders']
            names = re.findall(r'\(([^():]+):', binders)
            args = ' '.join(' '.join(x.split()) for x in names)
        else:
            args = ' '.join('nma%d' % i for i in range(len(d['argtys'])))
            binders = ' '.join('(nma%d : %s)' % (i, t) for i, t in enumerate(d['argtys']))
        terms = ['(%s %s)' % (f, args) for f in rel.get(d['name'], [])]
        props = [(p, call_of(b[0], H)) if len(b) == 1 else (p, None) for p, b in d['arms']]
        if any(c for _, c in props) and ('nmP_' + nm) not in drop:
            if d['matchstyle']:
                hdr = 'partial def nmP_%s %s : ℕ × List ℕ :=\n%s\n' % (nm, d['binders'], d['matchline'])
            else:
                hdr = 'partial def nmP_%s : %s → ℕ × List ℕ\n' % (nm, ' → '.join(d['argtys']))
            body = ''
            for p, c in props:
                if c:
                    body += '%s| %s => nm_%s %s\n' % (ind, p, c[0].replace('.', '_'), c[1])
                else:
                    body += '%s| %s => (NMBIG, [])\n' % (ind, p)
            mut.append(hdr + body)
            terms.append('(nmP_%s %s)' % (nm, args))
        e = '(NMBIG, [])'
        for t in terms:
            e = 'nmMin %s (%s)' % (t, e) if e != '(NMBIG, [])' else t
        mut.append('partial def nm_%s %s : ℕ × List ℕ := %s\n' % (nm, binders, e))
    if mut:
        out.append('mutual\n' + '\n'.join(mut) + 'end\n')
    return out, H, rel_count

RUNNER = r'''
def nmCap (d : ℕ) : ℕ := if d < 63 then d else 63

def nmDec (i : ℕ) : ℕ := Nat.log2 i

def nmBump (xs : List (List ℕ × ℕ)) (k : List ℕ) : List (List ℕ × ℕ) :=
  match xs.find? (fun p => p.1 == k) with
  | some _ => xs.map (fun p => if p.1 == k then (p.1, p.2 + 1) else p)
  | none => if xs.length < 64 then xs ++ [(k, 1)] else xs

partial def nmLoop (s : SegState) (i N : ℕ) (hist : Array ℕ) (firsts : Array ℕ) (samp : List (List ℕ × ℕ)) : IO Unit := do
  if i ≥ N then
    IO.println s!"END {i} {hist} {firsts}"
    IO.println s!"SAMP {samp}"
    return
  let r := NMCALL
  let d := nmCap r.1
  let samp := if d ≤ 2 then nmBump samp (d :: r.2) else samp
  let k := (nmDec (i+1)) * 64 + d
  let hist := hist.set! k (hist[k]! + 1)
  let firsts := if firsts[d]! == 0 then firsts.set! d (i+1) else firsts
  if i % 67108864 == 0 && i > 0 then
    IO.println s!"PROG {i} {hist} {firsts}"
    (← IO.getStdout).flush
  match STEPCALL with
  | none => do
    IO.println s!"HALT {i+1} {hist} {firsts}"
    IO.println s!"SAMP {samp}"
  | some s' => nmLoop s' (i+1) N hist firsts samp

def main (args : List String) : IO Unit := do
  let n := (args.headD "1000").toNat!
  nmLoop s₀ 0 n (Array.replicate (64*64) 0) (Array.replicate 64 0) []
'''

def build(path, out, drop=set()):
    src = open(path).read()
    m = re.search(r'match (stepMacro[^\n]*?) with\n', src)
    stepcall = m.group(1)
    cut = src.index('partial def loop')
    body, H, nrel = gen(src[:cut], drop)
    if 'stepMacro' not in H:
        return None, H, nrel
    nmcall = stepcall.replace('stepMacro', 'nm_stepMacro', 1)
    text = src[:cut] + '\n'.join(body) + RUNNER.replace('NMCALL', nmcall).replace('STEPCALL', stepcall)
    open(out, 'w').write(text)
    return text, H, nrel

if __name__ == '__main__':
    t, H, n = build(sys.argv[1], sys.argv[2], set(sys.argv[3:]))
    print('H=%s relaxed=%d %s' % (sorted(H), n, 'OK' if t else 'NO-MEASURE'))
