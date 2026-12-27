"""Generate lean/ExcursionFam.lean: the end-move families of ExcursionRaw.lean restated on groups and words.

For each family xmNN of `excursion_families.txt` this writes a matcher `fNN` and `fNN_sound`:
* a family read in state C (after a return): from `app U0 (GL out blank)` with the old tape `y`, if `y` matches the
  family's prefix, the next carry start is `GL gs' blank` with `U1 ++ y'` on its right;
* a family read in state E (after an E-turn at the right end of the groups): the same from
  `app [1,1,1] (rep P [1,0] (GL r blank))`.
The new groups are read off the symbolic run (`symtm`) by parsing its final left word into groups; the proof
re-brackets the repeat `(010010)^k` with `TM.rep_rotate` (it always becomes groups 2.1).
usage: python3 excursion_fam_lean.py > ../lean/ExcursionFam.lean
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
sys.path.insert(0, HERE)
import bbtools.symtm as S  # noqa
from bbtools.symtm import Config, Ctx, Blank, Rep  # noqa
from excursion_lean import FAMILIES, m, cs_stop  # noqa

W21 = [1, 1, 1, 0, 1, 0]   # group 2.1, nearest cell first


def L(cells):
    return "[" + ", ".join("true" if c else "false" for c in cells) + "]"


def parse_nf(cells):
    """Groups (p, q), nearest first, of a nearest-first cell list = [1,1]*q [1,0]*p per group (q >= 1).
    Returns (groups, last) where `last` = (q, a) if the list ends inside a group: [1,1]*q [1,0]*a and no more."""
    if len(cells) % 2:
        return None
    pairs = [tuple(cells[i:i + 2]) for i in range(0, len(cells), 2)]
    gs = []
    i = 0
    while i < len(pairs):
        q = 0
        while i < len(pairs) and pairs[i] == (1, 1):
            q += 1; i += 1
        p = 0
        while i < len(pairs) and pairs[i] == (1, 0):
            p += 1; i += 1
        if i < len(pairs) and pairs[i] not in ((1, 1),):
            return None
        if q == 0:
            return None
        gs.append((p, q))
    return gs


def split_right(toks):
    pre, rep, post, end = [], None, [], None
    for t in toks:
        if isinstance(t, int):
            (post if rep is not None else pre).append(t)
        elif isinstance(t, Rep):
            assert rep is None and t.word == (0, 1, 0, 0, 1, 0)
            rep = t
        else:
            end = t
    return pre, rep, post, end


def gen(n, st):
    start = Config.parse(st)
    c = start.copy()
    S.run(m, c, lambda c: (not c.steps.is_zero()) and cs_stop(c), max_moves=200000, rotate=True)
    state = "C" if start.state == 2 else "E"
    ell = [t for t in start.left if isinstance(t, int)]
    pre, rep, post, end = split_right(start.right)
    blank = isinstance(end, Blank)
    if rep is not None:
        assert str(rep.n) == "k", rep.n
    # end left: Ctx, lit1 ints, [Rep], lit2 ints  (reading order)
    el = c.left[1:]
    lit1, erep, lit2 = [], None, []
    for t in el:
        if isinstance(t, int):
            (lit2 if erep is not None else lit1).append(t)
        else:
            erep = t
    er = c.right
    assert er[:3] == [0, 0, 1]
    tail = [t for t in er[3:] if isinstance(t, int)]
    assert all(isinstance(t, int) for t in er[3:-1]) and isinstance(er[-1], (Ctx, Blank))
    l1nf, l2nf = lit1[::-1], lit2[::-1]
    if erep is not None:
        wnf = list(erep.word[::-1])
        assert str(erep.n) == "k"
        assert l2nf + wnf == W21 + l2nf, (n, l2nf, wnf)
    T2 = l2nf + l1nf
    nm = "f%02d" % n
    raw = "xm%02d_raw" % n
    ks = "k " if rep is not None else ""
    out = []
    out.append(f"/-- `{st}` ==> `{c}` -/")
    if state == "C":
        if ell == [1, 0]:
            Lterm = "(cons false (GL out blank))"
            gsr = parse_nf(T2 + [0])
            assert gsr is not None, (n, T2)
            groups = "[" + ", ".join(f"({p}, {q})" for p, q in gsr) + "]"
            newgs = (f"List.replicate k (2, 1) ++ {groups} ++ out" if erep is not None else f"{groups} ++ out")
            args, sig, startl = "(out : List Grp)", "out", "app U0 (GL out blank)"
        else:
            return None   # hand-written (xm12)
    else:
        if ell == [1, 1]:
            Lterm = "(cons true (rep P [true, false] (GL r blank)))"
            cells = T2 + [1]
            # cells = groups ++ [1,1]*q0 : last group (P, q0)
            gsr = parse_nf(cells)
            assert gsr is not None and gsr[-1][0] == 0, (n, cells, gsr)
            last = f"(P, {gsr[-1][1]})"
            gl = gsr[:-1]
            pv = "P"
        elif ell == [1, 1, 1, 1]:
            Lterm = "(cons false (rep P [true, false] (GL r blank)))"
            cells = T2 + [0]
            gsr = parse_nf(cells)
            assert gsr is not None, (n, cells)
            a, q0 = gsr[-1]
            last = f"(P' + {a}, {q0})"
            gl = gsr[:-1]
            pv = "P"
            Lterm = "(cons false (rep P' [true, false] (GL r blank)))"
        else:
            raise ValueError(st)
        groups = "[" + ", ".join(f"({p}, {q})" for p, q in gl) + "]"
        inner = f"{groups} ++ {last} :: r"
        newgs = f"List.replicate k (2, 1) ++ {inner}" if erep is not None else inner
        args, sig, startl = "(P : Nat) (r : List Grp)", "P r", f"app [true, true, true] (rep {pv} [true, false] (GL r blank))"
    # matcher
    if rep is not None:
        m_call, pat = f"mfam {L(pre)} {L(post)} y", "some (k, rest)"
    else:
        m_call, pat = f"mlit {L(pre)} y", "some rest"
    if blank:
        res = f"if rest.all (· == false) then some ({newgs}, {L(tail)}) else none"
    else:
        res = f"some ({newgs}, {L(tail)} ++ rest)"
    out.append(f"def {nm} {args} (y : List Bool) : Option (List Grp × List Bool) :=")
    if ell == [1, 1, 1, 1]:
        out.append(f"  match P, {m_call} with\n  | P' + 1, {pat} => {res}\n  | _, _ => none")
    else:
        out.append(f"  match {m_call} with\n  | {pat} => {res}\n  | _ => none")
    out.append("")
    out.append(f"theorem {nm}_sound {args} (y : List Bool) (gs' : List Grp) (y' : List Bool) (h : {nm} {sig} y = some (gs', y')) :")
    out.append(f"    ∃ n, steps n ⟨{startl}, app y blank, .{state}⟩ = some ⟨GL gs' blank, app U1 (app y' blank), .B⟩ := by")
    out.append(f"  unfold {nm} at h")
    out.append("  split at h")
    pp = "P' " if ell == [1, 1, 1, 1] else ""
    if rep is not None:
        out.append(f"  · rename_i {pp}k rest hm")
        out.append("    have hy := mfam_spec hm")
    else:
        out.append(f"  · rename_i {pp}rest hm")
        out.append("    have hy := mlit_spec hm")
    ind = "    "
    if blank:
        out.append(ind + "split at h")
        out.append(ind + "· rename_i hz")
        ind = "      "
    out.append(ind + "simp only [Option.some.injEq, Prod.mk.injEq] at h")
    out.append(ind + "obtain ⟨rfl, rfl⟩ := h")
    out.append(ind + "subst hy")
    Rterm = "blank" if blank else "(app rest blank)"
    rawargs = (ks + Lterm + ("" if blank else " " + Rterm)).strip()
    out.append(ind + f"refine ⟨_, steps_bridge trans ({raw} {rawargs}) rfl ?_ ?_⟩")
    zb = ", app_zeros_blank rest hz" if blank else ""
    out.append(ind + f"· (try simp only [← app_app, app_repw{zb}]); rfl")
    if erep is not None:
        rot = f"rw [rep_rotate k {L(l2nf)} {L(wnf)} {L(W21)} rfl, GL_append, GL_rep21]; "
        endl = f"app {L(l2nf)} (rep k {L(wnf)} (app {L(l1nf)} {Lterm}))"
    else:
        rot = ""
        endl = f"app {L(l1nf)} {Lterm}"
    endr = f"app {L([0, 0, 1] + tail)} {Rterm}"
    out.append(ind + f"· show (⟨{endl}, {endr}, .B⟩ : Config) = _")
    if blank:
        out.append(ind + f"  {rot}(try simp only [← app_app]); rfl")
    else:
        out.append(ind + f"  {rot}(try simp only [← app_app]); rfl")
    if blank:
        out.append("    · simp at h")
    out.append("  · simp at h")
    return state, nm, "\n".join(out)


def main():
    parts, cs, es = [], [], []
    for n, st in enumerate(FAMILIES, 1):
        r = gen(n, st)
        if r is None:
            print(f"-- skipped xm{n:02d}: {st}", file=sys.stderr)
            continue
        state, nm, txt = r
        (cs if state == "C" else es).append(nm)
        parts.append(txt)
    head = ("import Excursion\n\n/-! The end-move families of an excursion on groups and words (generated by "
            "`py/excursion_fam_lean.py`; see `XPass.lean`). -/\n\nset_option linter.unusedSimpArgs false\n\n"
            "namespace U89727\n\nopen TM\n\n")
    sys.stdout.write(head + "\n\n".join(parts) + "\n\n")
    sys.stdout.write("/-- The C-families, tried in order. -/\ndef famsC : List (List Grp → List Bool → Option (List Grp × List Bool)) :=\n  [" + ", ".join(cs) + "]\n\n")
    sys.stdout.write("/-- The E-families, tried in order. -/\ndef famsE : List (Nat → List Grp → List Bool → Option (List Grp × List Bool)) :=\n  [" + ", ".join(es) + "]\n\n")
    sys.stdout.write("theorem famsC_sound : ∀ f ∈ famsC, SoundC f := by\n  simp only [famsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n  exact ⟨" + ", ".join(c + "_sound" for c in cs) + "⟩\n\n")
    sys.stdout.write("theorem famsE_sound : ∀ f ∈ famsE, SoundE f := by\n  simp only [famsE, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n  exact ⟨" + ", ".join(c + "_sound" for c in es) + "⟩\n\n")
    print("C:", cs, "E:", es, file=sys.stderr)
    sys.stdout.write("end U89727\n")


if __name__ == "__main__":
    main()
