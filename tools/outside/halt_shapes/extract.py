"""Turn DeepMind's statements "this tape halts" into tapes.

usage: python3 tools/outside/halt_shapes/extract.py SRC WORK [MACHINE...]

SRC holds the checkouts named in dm_extract.SOURCES. For every statement of a machine's reduction files whose conclusion
is only a halt, a Lean program is made from their definitions that draws random values for the statement's arguments and
prints the tapes it speaks about, as "state left|head|right" (left word nearest cell first). A hypothesis that Lean
cannot decide on the samples is dropped and listed; shapes.py then runs every tape on the machine, which decides.
Writes WORK/decoded.json. About 4 minutes with 3 workers.
"""
import json
import os
import re
import resource
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import dm_extract as X  # noqa: E402

LIMIT = 13 << 30     # address space of one Lean process, which reserves about 9 GB when it starts
SRC = sys.argv[1] if len(sys.argv) > 1 else ""
with open(os.path.join(HERE, "..", "sources.json")) as f:
    S = json.load(f)["deepmind"]


def halting_statements(m):
    """[(name, binders, text)] of the statements that conclude a halt and nothing else"""
    files = [os.path.join(SRC, f["dir"], f["path"]) for f in S[m] if "/BB6/Accel" in f["path"]]
    if not files:
        return []
    out = []
    for n, b, t, _ in X.statements(files):
        if (re.search(r"isNone|[Hh]alts?\b|HaltsFrom|= none", t) or n.startswith("halt")) and \
                not re.search(r"∨|match |↔|evalCfg s\b", t) and re.search(r"isNone|[Hh]alts", t):
            out.append((n, b, t))
    return out


SMP = '''
def rnd (n : Nat) : StateM Nat Nat := do
  let s ← get
  let s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  set s
  return (s / 4294967296) % (max n 1)
class Smp (α : Type) where smp : Nat → StateM Nat α
export Smp (smp)
instance : Smp Nat := ⟨fun _ => do let k ← rnd 12; if k < 9 then rnd 4 else if k < 11 then rnd (min 9 LARGEST) else rnd LARGEST⟩
instance : Smp Bool := ⟨fun _ => return (← rnd 2) == 1⟩
instance : Smp Unit := ⟨fun _ => return ()⟩
instance {n : Nat} : Smp (Fin (n+1)) := ⟨fun _ => return Fin.ofNat (n+1) (← rnd (n+1))⟩
instance {n : Nat} : Smp (Fin n → Nat) := ⟨fun _ => do let a ← rnd 4; let b ← rnd 4; return fun i => if i.val % 2 == 0 then a else b⟩
instance {α β : Type} [Smp α] [Smp β] : Smp (α × β) := ⟨fun d => do let a ← smp d; let b ← smp d; return (a, b)⟩
instance {α β : Type} [Smp α] [Smp β] : Smp (α ⊕ β) := ⟨fun d => do if (← rnd 2) == 0 then return .inl (← smp d) else return .inr (← smp d)⟩
instance {α : Type} [Smp α] : Smp (Option α) := ⟨fun d => do if (← rnd 3) == 0 then return none else return some (← smp d)⟩
def smpL {α : Type} [Smp α] (d : Nat) : Nat → StateM Nat (List α) | 0 => return [] | n+1 => do let a ← smp d; let r ← smpL d n; return a :: r
instance {α : Type} [Smp α] : Smp (List α) := ⟨fun d => do let k ← rnd 6; smpL (d-1) (if k == 5 then 8 else k)⟩
instance : Smp (ListBlank (Fin 2)) := ⟨fun _ => do let k ← rnd 5; let l ← smpL 0 (if k == 0 then 0 else 4 * k + 4); return ListBlank.mk l⟩
def rawStr (c : Cfg (Fin 2) (Fin 6)) : String := cfgStr c
'''


def smp_inst(name, d):
    """Smp instance text for an inductive or structure"""
    if re.match(r'structure', d):
        body = d.split('where', 1)[-1].split('deriving')[0]
        fs = []
        for l in body.split('\n'):
            l = re.sub(r'--.*|/-.*?-/', '', l).strip()
            m = re.match(r'\(?([\w\'₀-₉ ]+?)\s*:\s*([^)]*(?:\([^)]*\)[^)]*)*)\)?$', l)
            if m:
                fs += [m.group(2)] * len(m.group(1).split())
        if not fs or re.search(r'\{|\(.*Type', d.split('where')[0]):
            return generic_struct(name, d)
        return f"instance : Smp {name} := ⟨fun d => do " + "; ".join(f"let x{i} ← smp d" for i in range(
            len(fs))) + "; return ⟨" + ", ".join(f"x{i}" for i in range(len(fs))) + "⟩⟩"
    head = d.split('where', 1)[0] if 'where' in d.split('|')[0] else d.split('|')[0]
    if re.search(r'\(.*Type|\{', head.replace(': Type', '', 1) if '(' not in head else head):
        return None
    body = re.sub(r'--[^\n]*|/-.*?-/', '', d[len(head):].split('deriving')[0], flags=re.S).replace('where', '', 1)
    cs = [c.strip() for c in body.split('|') if c.strip()]
    alts = []
    for c in cs:
        nm = re.match(r"[\w'₀-₉]+", c).group(0)
        r = c[len(nm):].strip()
        args = []
        for g in re.findall(r'\(([^:()]+):((?:[^()]|\([^()]*\))*)\)', r):
            args += [g[1].strip()] * len(g[0].split())
        if not args and ':' in r:
            t = r.split(':', 1)[1]
            args = [a.strip() for a in X.split_top(t, '→')][:-1]
        if any(re.search(r'\b' + re.escape(name) + r'\b', a) for a in args):
            continue
        alts.append((nm, args))
    if not alts:
        return None
    s = f"instance : Smp {name} := ⟨fun d => do\n  let k ← rnd {len(alts)}\n"
    for i, (nm, args) in enumerate(alts):
        a = "; ".join(f"let x{j} ← smp d" for j in range(len(args)))
        s += f"  if k == {i} then\n" + "".join(f"    let x{j} : {t} ← smp d\n" for j, t in enumerate(args)) + \
            f"    return .{nm} " + " ".join(f"x{j}" for j in range(len(args))) + "\n"
    nm, args = alts[0]
    s += "".join(f"  let x{j} : {t} ← smp d\n" for j, t in enumerate(args)) + \
        f"  return .{nm} " + " ".join(f"x{j}" for j in range(len(args))) + "⟩"
    return s


def generic_struct(name, d):
    if name == 'GuardedStackState':
        return "instance {M L R : Type} [Smp M] [Smp L] [Smp R] : Smp (GuardedStackState M L R) := ⟨fun d => do let a ← smp d; let b ← smp d; let c ← smp d; return ⟨a, b, c⟩⟩"
    if name == 'GLCState':
        return "instance {M L R : Type} [Smp M] [Smp L] [Smp R] : Smp (GLCState M L R) := ⟨fun d => do let a ← smp d; let b ← smp d; let c ← smp d; return ⟨a, b, c⟩⟩"
    return None


def lhs_of(t):
    m = X.ARROW.search(t) or re.search(r'\[\s*[A-Za-z][\w\'.₀-₉]*\s*\]\s*⊢\^', t)
    if m:
        i = m.start()
        dep = 0
        j = i - 1
        while j >= 0:
            if t[j] in ')]}⟩⦄':
                dep += 1
            elif t[j] in '([{⟨⦃':
                if dep == 0:
                    break
                dep -= 1
            elif dep == 0 and (t[j] in '∧→,'):
                break
            j -= 1
        return t[j + 1:i].strip()
    m = re.search(r'\b(?:Reaches(?:Plus|Star|In)?|multiStep)\b', t)
    if m:
        a = X.atoms(X.unparen(t[m.start():].split(' = ')[0].split(' ∧ ')[0]))
        return a[2] if a and len(a) > 2 else None


def parse(n, b, t):
    """binders [(name,type)], hyps [text], lhs"""
    bs = []
    hy = []

    def add(txt):
        g, rest = X.split_binders(txt)
        for x in g:
            if x[0] == '[':
                return None
            i = X.top(x[1:-1], ':')
            if i < 0:
                return None
            ns = x[1:1 + i].split()
            ty = x[2 + i:-1].strip()
            if ty.startswith('Type'):
                return None
            if len(ns) == 1 and re.match(
                r"_|h",
                ns[0]) and re.search(
                r'[=<>≥≤≠∈∉∨∧¬]|Valid|valid|Frames|∀|^\w+ ',
                ty) and not re.match(
                r'(List|ListBlank|Fin|Option|GuardedStack|GLC)\b',
                    ty):
                hy.append(ty)
            elif re.search(r'\s[=<>≥≤≠∈∉]\s|^Valid|^¬|^∀', ty):
                hy.append(ty)
            else:
                bs.extend((q, ty) for q in ns)
        return rest
    if b and add(b) is None:
        return None
    t = t.strip()
    while t.startswith('∀') or X.top(t, '→') >= 0:
        if t.startswith('∀'):
            i = X.top(t, ',')
            v = t[1:i].strip()
            if v.startswith('('):
                if add(v) is None:
                    return None
            elif ':' in v:
                q, ty = v.split(':', 1)
                bs.extend((z, ty.strip()) for z in q.split())
            else:
                bs.extend((z, '?') for z in v.split())
            t = t[i + 1:].strip()
        else:
            i = X.top(t, '→')
            hy.append(t[:i].strip())
            t = t[i + 1:].strip()
    l = lhs_of(t)
    return (bs, hy, l) if l else None


def one(m, largest=30):
    P = {m: halting_statements(m)}
    if not P[m]:
        return m, {}
    ex = X.Extractor(SRC)
    files = [os.path.join(SRC, f['dir'], f['path']) for f in X.files_of(SRC, m, S[m])]
    items = []
    st = {}
    for n, b, t in P[m]:
        if n in st:
            continue
        st[n] = {'binders': b, 'text': t}
        p = parse(n, b, t)
        if not p:
            st[n]['err'] = 'parse'
            continue
        items.append([n] + list(p))
    nodef = set()
    out = {}
    for it in items:
        # dropped hyps; the direct run decides
        it.append({i for i, h in enumerate(it[2]) if re.search('[Vv]alid|Frames|WF', h)})
    for round_ in range(14):
        defs, cfgs, _ = X.read(files, nodef)
        ex.order_shared(files)
        parts = []
        for k, (n, bs, hy, l, dr) in enumerate(items):
            if st[n].get('err'):
                continue
            q = [f"-- S:{k}\ndef smpS{k} : StateM Nat String := do"]
            for i, (v, ty) in enumerate(bs):
                if ty == '?':
                    a = X.atoms(X.unparen(l)) or ['']
                    c = cfgs.get(a[0])
                    ty = c[a.index(v) - 1] if c and v in a[1:] and a.index(v) <= len(c) else '?'
                    if ty == '?':
                        for h in hy:
                            a = X.atoms(X.unparen(re.split(' = ', h)[0])) or ['']
                            d = dict(defs).get(a[0], '')
                            g = X.split_binders(re.sub(r'^\w+\s+\S+?(?=[\s:({\[]|$)', '', d, count=1))[0] if d else []
                            if len(a) == 2 and a[1] == v and g and g[-1][0] == '(':
                                ty = g[-1][1:-1].split(':', 1)[1].strip()
                q.append(f"  let {v} : {ty} ← smp 3")
            ind = "  "
            for i, h in enumerate(hy):
                if i in dr:
                    continue
                q.append(f"-- H:{k}:{i}\n  if !(decide ({h})) then return \"\"")
            q.append(f"-- E:{k}\n  return cfgStr ({l})")
            parts.append("\n".join(q))
        have = {n for n, _ in defs} | {''}
        states = "\n".join(f"abbrev {c} : Fin 6 := {i}" for i, c in enumerate("ABCDEF") if c not in have)
        states += "\nnamespace SixState\n" + \
            "\n".join(f"abbrev {c} : Fin 6 := {i}" for i, c in enumerate("ABCDEF")) + "\nend SixState"
        used = ex.used_shared(defs, parts)
        body = X.prune(used + defs, "\n".join(parts))
        insts = []
        for nm, d in used + defs:
            if re.match('inductive|structure', d) and \
                    re.search(r'\b(inductive|structure)\s+' + re.escape(nm) + r'(?![\w])', body):
                s = smp_inst(nm, d)
                if s and nm not in nodef:
                    insts.append(f"-- I:{nm}\n" + s)
        main = "\n".join(
            f'#eval (do\n  for i in [0:1500] do\n    let r := (smpS{k}.run (i * 7919 + 13)).1\n'
            f'    if r != "" then IO.println s!"@{k} {{r}}" : IO Unit)'
            for k, it in enumerate(items) if not st[it[0]].get('err'))
        txt = "\n\n".join([ex.prelude, X.POWER if '^[' in body + "".join(parts)
                          else '', states, body, SMP.replace("LARGEST", str(largest))] + insts + parts + [main, '#eval IO.println "@end"'])
        try:
            r = subprocess.run([X.LEAN, '--stdin'], input=txt, capture_output=True, text=True, timeout=40,
                               preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT)))
            if not re.search('^@end$', r.stdout, re.M):         # out of memory
                raise subprocess.TimeoutExpired('lean', 0)
            r = r.stdout
        except subprocess.TimeoutExpired:       # 2^n cells for some argument n: draw smaller numbers
            if largest > 4:
                return one(m, 9 if largest > 9 else 4)
            for it in items:
                st[it[0]].setdefault('err', 'timeout')
            break
        errs = [(int(a), b) for a, b in re.findall(r'^<stdin>:(\d+):\d+: error[^:]*: ?(.*)', r, re.M)]
        L = txt.split('\n')
        ch = False
        for ln, msg in errs:
            i = ln - 1
            while i > 0 and not re.match(
                r'(-- [SHEI]:|(@\[match_pattern\] )?(def|abbrev|inductive|structure|instance|notation|#eval))',
                    L[i]):
                i -= 1
            z = L[i]
            if z.startswith('def smpS'):
                z = L[i - 1]
            if z.startswith('-- H:'):
                _, k, j = z[3:].split(':')
                items[int(k)][4].add(int(j))
                ch = True
            elif z.startswith(('-- S:', '-- E:')):
                n = items[int(z[5:])][0]
                if not st[n].get('err'):
                    st[n]['err'] = msg[:200]
                    ch = True
            elif z.startswith('#eval'):
                pass
            elif z.startswith('-- I:'):
                nodef.add(z[5:])
            elif L[i - 1].startswith('-- I:'):
                if L[i - 1][5:] not in nodef:
                    nodef.add(L[i - 1][5:])
                    ch = True
            else:
                q = re.match(r"(?:@\[match_pattern\] )?\w+\s+([^\s:({\[]+)", z)
                if q and q.group(1) not in nodef:
                    nodef.add(q.group(1))
                    ch = True
        if not ch:
            for k, s in re.findall(r'^@(\d+) (.*)$', r, re.M):
                out.setdefault(items[int(k)][0], []).append(s)
            break
    for it in items:
        n = it[0]
        st[n]['dropped_hyps'] = [it[2][i] for i in sorted(it[4])]
        st[n]['samples'] = sorted(set(out.get(n, [])), key=lambda z: (len(z), z))[:400]
    return m, st


if __name__ == "__main__":
    work, only = sys.argv[2], sys.argv[3:]
    res = {}
    with ProcessPoolExecutor(3) as e:
        for m, st in e.map(one, only or list(S)):
            if st:
                res[m] = st
    with open(os.path.join(work, "decoded.json"), "w") as f:
        json.dump(res, f)
    n = [s for r in res.values() for s in r.values()]
    print(len(res), "machines,", len(n), "statements,", sum(1 for s in n if s.get("samples")), "turned into tapes")
