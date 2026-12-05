#!/usr/bin/env python3
"""Extract the computable core (inductives, structures, defs) of a DeepMind word-run reduction
file into a standalone Lean-core file, dropping proofs. Declarations that fail to elaborate
without Mathlib are dropped iteratively (they are proof-side helpers: Cfg, ListBlank, Prop)."""
import re, subprocess, sys, os, json

LEAN = os.environ.get('LEAN', 'lean')  # Lean v4.35.0-rc4 (no Mathlib needed)
HERE = os.path.dirname(os.path.abspath(__file__))
KEEP = ('def', 'abbrev', 'inductive', 'structure', 'instance', 'namespace', 'end', 'open', 'mutual')


def strip_block_comments(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            if src[i] == '\n': out.append('\n')
            i += 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)


def chunks(src):
    src = strip_block_comments(src)
    lines = [re.sub(r'\s--.*$', '', l) if not l.startswith('--') else '' for l in src.split('\n')]
    cur, res = [], []
    inmut = False
    for l in lines:
        if inmut:
            cur.append(l)
            if l.strip() == 'end' and not l[0].isspace():
                inmut = False
            continue
        if l.strip() == 'mutual':
            if cur: res.append(cur)
            cur = [l]; inmut = True; continue
        if l and not l[0].isspace() and not l.startswith(')') and not l.startswith('|') and not l.startswith('where') \
                and not l.startswith('termination_by') and not l.startswith('decreasing_by'):
            if cur: res.append(cur)
            cur = [l]
        else:
            cur.append(l)
    if cur: res.append(cur)
    return res


def head_kind(first):
    s = first
    s = re.sub(r'^@\[[^\]]*\]\s*', '', s)
    while True:
        m = re.match(r'^(private|protected|noncomputable|public|partial|unsafe|nonrec)\s+', s)
        if not m: break
        s = s[m.end():]
    s = re.sub(r'^@\[[^\]]*\]\s*', '', s)
    return s.split(' ')[0] if s else '', s


def prepare(paths):
    out = []
    opened = set()
    for p in paths:
        for c in chunks(open(p).read()):
            kind, rest = head_kind(c[0])
            if kind not in KEEP: continue
            if kind == 'mutual':
                inner = [head_kind(x)[0] for x in c[1:] if x and not x[0].isspace()]
                if any(k in ('theorem', 'lemma') for k in inner): continue
            if kind == 'end':
                nm = rest.split()[1] if len(rest.split()) > 1 else None
                if nm is None or nm not in opened: continue
            if kind == 'namespace':
                opened.add(rest.split()[1])
            if kind == 'open':
                names = [n for n in rest.split()[1:] if n.startswith('BusyBeaver') or n in ('Nat',)]
                if not names: continue
                c = ['open ' + ' '.join(names)]
            if kind == 'instance':
                pass
            c2, skip = [], False
            for ln in c:
                st = ln.lstrip()
                ind = len(ln) - len(st)
                if skip:
                    if ln.strip() == '' or ind > dind or (ind == dind and not re.match(r'(private |def |theorem |termination_by|decreasing_by|@\[|end\b|noncomputable )', st)) and not ln[:1].isalpha():
                        continue
                    skip = False
                if st.startswith('decreasing_by'):
                    c2.append(' ' * ind + 'decreasing_by all_goals sorry'); skip = True; dind = ind; continue
                c2.append(ln)
            c = c2
            body = '\n'.join(c).rstrip()
            body = body.replace('@[expose] ', '').replace('Type*', 'Type _')
            if kind == 'inductive' and 'deriving' in body and 'Repr' not in body:
                body = re.sub(r'deriving ([^\n]*)', lambda m: 'deriving ' + m.group(1) + ', Repr', body)
            elif kind == 'inductive' and 'deriving' not in body:
                body += '\n  deriving DecidableEq, Repr'
            name = None
            if kind in ('def', 'abbrev', 'inductive', 'structure'):
                m = re.match(r'(\S+)', rest[len(kind):].strip())
                name = m.group(1) if m else None
            out.append({'kind': kind, 'name': name, 'text': body})
    return out


def build(decls, prelude, path):
    text = open(prelude).read() + '\n'
    starts = []
    line = text.count('\n') + 1
    for d in decls:
        starts.append(line)
        text += d['text'] + '\n\n'
        line += d['text'].count('\n') + 2
    open(path, 'w').write(text)
    return starts


def compile_errors(path):
    r = subprocess.run([LEAN, path], capture_output=True, text=True, timeout=3000)
    errs = []
    for m in re.finditer(r'^[^\n:]+:(\d+):(\d+): error', r.stdout + r.stderr, re.M):
        errs.append(int(m.group(1)))
    return errs, r.stdout + r.stderr


def extract(paths, prelude, outpath, must=('stepMacro',), rounds=30):
    decls = prepare(paths)
    for rnd in range(rounds):
        starts = build(decls, prelude, outpath)
        errs, log = compile_errors(outpath)
        if not errs:
            return decls, log
        bad = set()
        for e in errs:
            idx = max(i for i, s in enumerate(starts) if s <= e) if any(s <= e for s in starts) else None
            if idx is not None: bad.add(idx)
        if not bad:
            raise SystemExit('errors in prelude?\n' + log[:3000])
        for i in sorted(bad, reverse=True):
            if decls[i]['kind'] in ('namespace', 'end', 'open'):
                raise SystemExit('error in structural line %r\n%s' % (decls[i]['text'], log[:3000]))
            if decls[i]['name'] and decls[i]['name'].split('.')[-1] in must:
                print(log[:6000]); raise SystemExit('must-keep decl failed: ' + decls[i]['name'])
            sys.stderr.write('drop %s\n' % decls[i]['name'])
            del decls[i]
    raise SystemExit('did not converge')


if __name__ == '__main__':
    out = sys.argv[1]
    paths = sys.argv[2:]
    decls, log = extract(paths, os.environ.get('PRELUDE', os.path.join(os.environ.get('WROUT', 'out'), 'prelude2.lean')), out)
    print('kept', len(decls))
