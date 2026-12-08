"""Split a generated Lean file into parts under a size limit (the merge train takes files under 1 MB).

usage: python3 lean_split.py FILE.lean [LIMIT_BYTES]

FILE.lean keeps its name and becomes the last part; the earlier parts are FILEPart1.lean, FILEPart2.lean, ...,
each importing the one before, so modules that import FILE see every declaration as before. The file must have
the shape the generators here write: imports, a module comment, set_option lines, `namespace N`, `open ...`
lines, top-level declarations, `end N`. Prints the part names in dependency order (for check.sh).
"""
import os, re, sys

START = re.compile(r'^(?:(?:theorem|def|abbrev|private|instance|lemma|structure|inductive|noncomputable|example|protected)\b|@\[|/--)')

def split(path, limit=900_000):
    src = open(path).read()
    if len(src.encode()) <= limit:
        return [os.path.basename(path)]
    lines = src.split('\n')
    imports = [l for l in lines if l.startswith('import ')]
    ns_i = next(i for i, l in enumerate(lines) if l.startswith('namespace '))
    ns = lines[ns_i].split()[1]
    opts = [l for l in lines[:ns_i] if l.startswith('set_option ')]
    j = ns_i + 1
    opens = []
    while j < len(lines) and (lines[j].strip() == '' or lines[j].startswith('open ')):
        if lines[j].startswith('open '): opens.append(lines[j])
        j += 1
    end_i = max(i for i, l in enumerate(lines) if l.strip() == 'end ' + ns)
    head_doc = '\n'.join(l for l in lines[:ns_i] if not l.startswith('import ') and not l.startswith('set_option ')).strip()
    body = lines[j:end_i]
    # blocks: a declaration starts at a START line; a doc comment /-- glues to the declaration after it
    blocks, cur, has_decl = [], [], False
    for l in body:
        if START.match(l):
            if cur and has_decl:
                blocks.append(cur); cur, has_decl = [], False
            if not l.startswith('/--'):
                has_decl = True
        cur.append(l)
    if cur: blocks.append(cur)
    # a private declaration must stay with whatever uses it: keep everything from the first private on together
    parts, size, acc = [], 0, []
    first_priv = next((k for k, b in enumerate(blocks) if b[0].startswith('private')), None)
    for k, b in enumerate(blocks):
        t = '\n'.join(b) + '\n'
        if acc and size + len(t.encode()) > limit and (first_priv is None or k <= first_priv):
            parts.append(acc); acc, size = [], 0
        acc.append(t); size += len(t.encode())
    parts.append(acc)
    base = os.path.splitext(path)[0]; name = os.path.basename(base)
    names = []
    prev_imports = imports
    for p, chunk in enumerate(parts):
        last = p == len(parts) - 1
        fname = base + ('' if last else 'Part%d' % (p + 1)) + '.lean'
        doc = head_doc if p == 0 else '/-! Part %d of %d of `%s.lean` (split by `py/lean_split.py` to keep files under 1 MB). -/' % (p + 1, len(parts), name)
        if last and p > 0:
            doc = '/-! The last part of `%s.lean`; earlier parts are `%sPart1.lean` ... (split by `py/lean_split.py`). -/' % (name, name)
        text = '\n'.join(prev_imports) + '\n\n' + doc + '\n\n' + '\n'.join(opts) + '\n\nnamespace ' + ns + '\n\n' + '\n'.join(opens) + '\n\n' + ''.join(chunk) + '\nend ' + ns + '\n'
        open(fname, 'w').write(text)
        names.append(os.path.basename(fname))
        prev_imports = ['import ' + name + 'Part%d' % (p + 1)]
    return names

if __name__ == '__main__':
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 900_000
    print(' '.join(split(sys.argv[1], lim)))
