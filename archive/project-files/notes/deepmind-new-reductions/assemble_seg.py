#!/usr/bin/env python3
"""Assemble one Lean module proving IsHalt A <-> IsHalt B for two machines whose DeepMind segmented
reductions (cryptids PRs 70-74) share the macro step `stepMacro`, the start `s₀` and every type they use.

A's proof file is copied whole (in its own namespace). From B's file, every declaration whose text differs
from A's declaration of the same name (after replacing the machine names), and every declaration that
mentions one of those (transitively), is copied into B's namespace with the suffix `_B`; all other names
then resolve to A's identical declarations through `open`. To each side we add `stepMacro_none_halts`,
read off the `none` branch of DeepMind's own `segmented_system_closed`. The final theorem applies
`Equivalences.isHalt_iff_orbit_none` to both machines with the same orbit.

usage: assemble_seg.py A_proof.lean B_proof.lean MODULE_NAME OUT.lean
"""
import re, sys

A, B, MOD, OUT = sys.argv[1:5]
srcA, srcB = open(A).read(), open(B).read()
nsA = re.search(r'^namespace (\S+)', srcA, re.M).group(1)
nsB = re.search(r'^namespace (\S+)', srcB, re.M).group(1)
idA, idB = nsA.split('.M_')[1], nsB.split('.M_')[1]
rleA, rleB = idA.replace('HHH', '---'), idB.replace('HHH', '---')

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |partial )*'
                  r'(def|abbrev|theorem|lemma|inductive|structure|instance)\s+([^\s:({\[]+)')


def none_lemma(src):
    """`stepMacro_none_halts`, from the none branch of `segmented_system_closed`."""
    m = re.search(r'^theorem segmented_system_closed[^\n]*\n(.*?)(?=^\S)', src, re.M | re.S)
    body = m.group(0)
    head, rest = body.split(':= by', 1)
    some_start = rest.index("| some s' =>")
    none_start = rest.index('| none =>')
    indent = re.search(r'\n(\s*)\| some', rest).group(1)
    rest = (rest[:some_start] + "| some s' =>\n" + indent + "  rw [hsm] at hnone; nomatch hnone\n" + indent
            + rest[none_start:])
    rest = rest.replace('Or.inr ', '')
    args = re.search(r'segmented_system_closed\s*(\(s : SegState\)\s*\((\w+) : ValidSeg s\))', head)
    hv = args.group(2)
    if hv == '_':
        args_txt = '(s : SegState) (hv : ValidSeg s)'
        rest = rest.replace('segmented_step_sound s s\' _ hsm', "segmented_step_sound s s' hv hsm")
    else:
        args_txt = args.group(1)
    stmt = ('theorem stepMacro_none_halts ' + args_txt + ' (hnone : stepMacro s = none) :\n'
            '    ∃ cfg\', ((evalCfg s) [target_tm]⊢⁺ cfg\') ∧ (step target_tm cfg\').isNone :=')
    return stmt + ' by' + rest.rstrip() + '\n'


def add_none_lemma(src):
    lem = none_lemma(src)
    return src.replace('-- END EXPLORATORY DEFINITIONS AND LEMMAS', lem + '\n-- END EXPLORATORY DEFINITIONS AND LEMMAS', 1)


def chunks(body):
    """Split into top-level chunks; doc comments and attribute lines stay with the declaration after them."""
    lines = body.split('\n')
    out, cur, pending = [], [], []
    i = 0
    in_doc = False
    for l in lines:
        if in_doc:
            pending.append(l)
            if '-/' in l:
                in_doc = False
            continue
        top = l and not l[0].isspace() and not l.startswith(('|', ')', 'termination_by', 'decreasing_by', 'where'))
        if top and (l.startswith('/--') or l.startswith('/-')):
            if cur:
                out.append(cur); cur = []
            pending.append(l)
            if '-/' not in l[2:]:
                in_doc = True
            continue
        if top and re.match(r'@\[[^\]]*\]\s*$', l):
            if cur:
                out.append(cur); cur = []
            pending.append(l)
            continue
        if top:
            if cur:
                out.append(cur)
            cur = pending + [l]; pending = []
        else:
            if pending:
                cur += pending; pending = []
            cur.append(l)
    if cur:
        out.append(cur)
    if pending:
        out.append(pending)
    res = []
    for c in out:
        text = '\n'.join(c)
        name, kind = None, None
        for l in c:
            m = DECL.match(l)
            if m:
                kind, name = m.group(1), m.group(2)
                break
            if l.startswith(('/-', '@[')) or l.strip() == '' or '-/' in l or (c and l in c and l.startswith(' ')):
                continue
            break
        res.append(dict(name=name, kind=kind, text=text))
    return res


def inner(src, ns):
    b = src.split('namespace ' + ns, 1)[1]
    return b.rsplit('end ' + ns, 1)[0]


def norm(t):
    return t.replace(idA, 'MACH').replace(idB, 'MACH').replace(rleA, 'MACH').replace(rleB, 'MACH')


srcA, srcB = add_none_lemma(srcA), add_none_lemma(srcB)
cA, cB = chunks(inner(srcA, nsA)), chunks(inner(srcB, nsB))
textA = {c['name']: norm(c['text']) for c in cA if c['name']}


def mentions(text, n):
    return re.search(r'(?<![\w.\'])' + re.escape(n) + r'(?![\w\'])', text) is not None


namesB = [c['name'] for c in cB if c['name']]
keep = {c['name'] for c in cB if c['name'] and textA.get(c['name']) != norm(c['text'])}
changed = True
while changed:
    changed = False
    for c in cB:
        n = c['name']
        if n and n not in keep and any(mentions(c['text'], k) for k in keep):
            keep.add(n); changed = True
keep.discard('is_segmented_cryptid_tm')
shared = [n for n in namesB if n not in keep]
sys.stderr.write('B: %d declarations, %d shared with A, %d kept as _B\n' % (len(namesB), len(shared), len(keep)))

outB = []
skip_goal = False
for c in cB:
    t = c['text']
    if c['name'] == 'is_segmented_cryptid_tm':
        continue
    if c['name']:
        if c['name'] not in keep:
            continue
        for n in sorted(keep, key=len, reverse=True):
            t = re.sub(r'(?<![\w.\'])' + re.escape(n) + r'(?![\w\'])', n + '_B', t)
        outB.append(t)
    else:
        s = t.strip()
        if not s or s.startswith(('-- BEGIN', '-- END', '/-')):
            continue
        outB.append(t)

# imports: A's, plus OrbitIff
hdr_end = srcA.index('@[expose] public section')
header = srcA[:hdr_end].replace('module\n', 'module\n', 1)
header = re.sub(r'(public import BusyBeaver\.Defs\n)', r'\1public import BusyBeaver.BB6.Equivalences.OrbitIff\n', header, 1)
bodyA = srcA[hdr_end:].rstrip()
assert bodyA.endswith('end ' + nsA)

final = f'''
/-- Both machines halt from the blank tape exactly when the orbit of the shared `stepMacro` from the
shared `s₀` reaches `none`, so they halt together. -/
theorem halts_iff_pair :
    IsHalt {nsA}.target_tm ↔ IsHalt target_tm_B := by
  rw [Equivalences.isHalt_iff_orbit_none {nsA}.target_tm {nsA}.ValidSeg {nsA}.evalCfg stepMacro s₀
      {nsA}.segmented_step_sound {nsA}.stepMacro_none_halts {nsA}.valid_s₀
      {nsA}.init_reaches_segmented_system,
    Equivalences.isHalt_iff_orbit_none target_tm_B {"ValidSeg_B" if "ValidSeg" in keep else "ValidSeg"} evalCfg_B stepMacro s₀
      segmented_step_sound_B stepMacro_none_halts_B {"valid_s₀_B" if "valid_s₀" in keep else "valid_s₀"}
      init_reaches_segmented_system_B]
'''
res = (header.replace('# Busy Beaver Machine', '# (assembled pair file) Busy Beaver Machine') + bodyA + '\n\nnamespace ' + nsB + '\nopen ' + nsA
       + '\n\nvariable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]\n\n' + '\n\n'.join(outB) + '\n' + final + '\nend ' + nsB + '\n')
open(OUT, 'w').write(res)
print(sorted(keep))
