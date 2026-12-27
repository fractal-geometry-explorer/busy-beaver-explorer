"""Write lean/FourOnes.lean for the three holdouts that share the table of 1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA--- (two of
them in a mirror, each started in another state).  At the left end (state A on a 1, blank behind) the machine comes back to
the left end before it can halt if (`any`) the tape has no four 1s in a row, or if (`two`) the fuel is not 1 and no four 1s
stand behind two 0s (001111, or 01111 right behind the head).  Checked by the kernel against tools/lean/TM/FourOnes.lean.

Each set is the n-gram closure of one sweep: A cells left of the head, B right of it, a cell is 0, 1 (visited) or 2, 3
(never visited, holding 0, 1).  Situations with the left-end state on a 1 and only never visited 0s on the left are the left
end and are not followed further.

usage: python3 tools/foursweep/gen_four_ones.py [MACHINE...]      (all three)
"""
import collections
import os
import re
import sys

HOLD = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "holdouts")
# machine: (state at the left end, is the machine a mirror image)
MACHINES = {
    "1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---": ("A", False),
    "1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---": ("E", True),
    "1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---": ("C", True),
}


def rules(tm, mirror):
    flip = {"L": "R", "R": "L"} if mirror else {"L": "L", "R": "R"}
    return [[(int(r[i]), flip[r[i + 1]], "ABCDEF".index(r[i + 2])) if r[i] != "-" else None for i in (0, 3)]
            for r in tm.split("_")]


SIZE = {"any": (6, 7), "two": (6, 7)}   # one cell less on either side and the halting move is met


def far_ok(kind, s):
    return ("1111" if kind == "any" else "001111") not in s


def near_ok(kind, s):
    """The cells right behind the head, which stands on a 1."""
    if kind == "any":
        return far_ok(kind, "1" + s)
    fuel_one = s[:2] == "10" and s[2:4] != "10"
    return far_ok(kind, s) and not s.startswith("01111") and not fuel_one


class Halts(Exception):
    """The set is too coarse: it holds the halting move."""


def closure(far_ok, near_ok, blank_start, A, B, RULES, home, head=1):
    """The situations met from the end `home` (on the symbol `head`), and from the blank tape in state A if asked.
    Raises Halts if the halting move is met."""
    pa, pb = 4 ** (A - 1), 4 ** (B - 1)
    blank = sum(2 * 4 ** i for i in range(A))
    far = [collections.defaultdict(set), collections.defaultdict(set)]   # left, right: word less its last cell -> last cells
    wait = [collections.defaultdict(list), collections.defaultdict(list)]
    seen, todo = set(), []

    def push(s):
        if s not in seen:
            seen.add(s)
            todo.append(s)

    def add(side, w, p):
        k, d = w % p, w // p
        if d not in far[side][k]:
            far[side][k].add(d)
            for f in wait[side][k]:
                f(d)

    def join(side, k, f):
        wait[side][k].append(f)
        for d in list(far[side][k]):
            f(d)

    def step(q, h, l, r):
        if RULES[q][h] is None:
            raise Halts
        w, d, p = RULES[q][h]
        if d == "R":
            add(0, l, pa)
            join(1, r // 4, lambda y: push((p, r % 4 % 2, (w + 4 * l) % 4 ** A, r // 4 + y * pb)))
        else:
            add(1, r, pb)
            join(0, l // 4, lambda y: push((p, l % 4 % 2, l // 4 + y * pa, (w + 4 * r) % 4 ** B)))

    add(0, blank, pa)
    for m in range(1 << B):
        bits = format(m, f"0{B}b")
        w = sum((2 + int(c)) * 4 ** i for i, c in enumerate(bits))
        if far_ok(bits):
            add(1, w, pb)
        if near_ok(bits):
            step(home, head, blank, w)
        if blank_start and m == 0:
            step(0, 0, blank, w)                 # the blank tape, state A
    while todo:
        q, h, l, r = todo.pop()
        if (q, h, l) != (home, head, blank):
            step(q, h, l, r)
    return seen, far


def tree(d):
    ks = sorted(d)

    def go(a, b):
        if a == b:
            return ".e"
        k = (a + b) // 2
        return f"(.n {go(a, k)} {ks[k]} [{', '.join(map(str, sorted(d[ks[k]])))}] {go(k + 1, b)})"

    return go(0, len(ks))


def wrap(name, term):
    lines, cur = [], f"def {name} : Tree :="
    for tok in term.split(" "):
        if len(cur) + len(tok) > 118:
            lines.append(cur)
            cur = " "
        cur += " " + tok
    return "\n".join(lines + [cur])


HEAD = """import Machine
import TM.FourOnes

/-! # {tm}: a halt needs four 1s in a row

Written by `tools/foursweep/gen_four_ones.py`: two certificates ({size}), checked by the kernel against `TM.FourOnes`.
`halt_four_ones`: if the run from blank tape halts, then at its last visit of the {side} end (state {home} on a 1, blank tape
{beyond}) the tape {word} has four 1s in a row, and either the fuel is 1 or four 1s stand behind two 0s. -/

namespace {ns}

open TM OneSweep
open TM.Untouched (Tree)

"""
MIRROR = """/-- The table with left and right exchanged. -/
def mirrored : St → Bool → Option (Bool × Dir × St)
{rows}

theorem mirrored_ok : ∀ q b, trans q b = (mirrored q b).map (fun t => (t.1, t.2.1.flip, t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

"""
PLAIN_END = """

/-- From the left end of any tape without four 1s in a row, a run that halts first comes back to the left end. -/
theorem sweep_returns_any {c d : Config} {n : Nat} (h : AtLeft .A c) (h4 : ¬ FourOnes c.r) (hs : steps n c = some d)
    (hh : step d = none) : ∃ m e, 0 < m ∧ m ≤ n ∧ steps m c = some e ∧ AtLeft .A e :=
  returns_any rfl CertAny.cert_ok CertAny.cert_start h h4 hs hh

/-- The same if the fuel is not 1 and no four 1s stand behind two 0s. -/
theorem sweep_returns_two {c d : Config} {n : Nat} (h : AtLeft .A c) (h1 : ¬ FuelOne c.r) (h2 : ¬ BehindZeros c.r)
    (hs : steps n c = some d) (hh : step d = none) : ∃ m e, 0 < m ∧ m ≤ n ∧ steps m c = some e ∧ AtLeft .A e :=
  returns_two rfl CertTwo.cert_ok CertTwo.cert_start h h1 h2 hs hh

/-- If the run from blank tape halts after `n` steps, then at its last visit of the left end, after `m` steps, the tape has
four 1s in a row, and either the fuel is 1 or four 1s stand behind two 0s. -/
theorem halt_four_ones {n : Nat} {d : Config} (hs : steps n init = some d) (hh : step d = none) :
    ∃ m e, m ≤ n ∧ steps m init = some e ∧ AtLeft .A e ∧ FourOnes e.r ∧ (FuelOne e.r ∨ BehindZeros e.r) ∧
      ∀ k x, 0 < k → k ≤ n - m → steps k e = some x → ¬ AtLeft .A x :=
  halt_needs rfl rfl CertAny.cert_ok CertTwo.cert_ok CertAny.cert_start CertTwo.cert_start CertAny.cert_blank hs hh
"""
MIRROR_END = """

/-- At the right end: state `HOME` on a 1, blank tape to the right. -/
def AtRight (c : Config) : Prop := c.st = .HOME ∧ c.r 0 = true ∧ ∀ i, c.r (i + 1) = false

/-- The tape read from the head cell to the left. -/
def leftward (c : Config) : Nat → Bool := cons (c.r 0) c.l

theorem mirror_right {c : Config} : AtRight (mirrorCfg id c) ↔ AtLeft .HOME c := Iff.rfl

theorem mirror_leftward (c : Config) : leftward (mirrorCfg id c) = c.r := by
  funext i; rcases i with _ | i <;> rfl

/-- If the run from blank tape halts after `n` steps, then at its last visit of the right end, after `m` steps, the tape read
to the left has four 1s in a row, and either the fuel is 1 or four 1s stand behind two 0s. -/
theorem halt_four_ones {n : Nat} {d : Config} (hs : steps n init = some d) (hh : step d = none) :
    ∃ m e, m ≤ n ∧ steps m init = some e ∧ AtRight e ∧ FourOnes (leftward e) ∧
      (FuelOne (leftward e) ∨ BehindZeros (leftward e)) ∧
      ∀ k x, 0 < k → k ≤ n - m → steps k e = some x → ¬ AtRight x := by
  have hm := fun k c => steps_mirror (δ := mirrored) (δ' := trans) mirrored_ok k c
  have hi : mirrorCfg id (blankCfg St.A) = init := mirrorCfg_blank id St.A
  have hs' : TM.steps trans n (mirrorCfg id (blankCfg St.A)) = some d := by rw [hi]; exact hs
  rw [hm] at hs'
  obtain ⟨d', h1, h2⟩ := Option.map_eq_some_iff.mp hs'
  subst h2
  have hh' : TM.step mirrored d' = none := by
    have k : TM.step trans (mirrorCfg id d') = none := hh
    rw [step_mirrorCfg mirrored trans id mirrored_ok] at k
    exact Option.map_eq_none_iff.mp k
  obtain ⟨m, e, mn, he, ha, hf, hz, hn⟩ := halt_needs (q₁ := St.A) rfl rfl CertAny.cert_ok CertTwo.cert_ok
    CertAny.cert_start CertTwo.cert_start CertAny.cert_blank h1 hh'
  refine ⟨m, mirrorCfg id e, mn, ?_, ha, by rw [mirror_leftward]; exact hf, by rw [mirror_leftward]; exact hz, ?_⟩
  · show TM.steps trans m init = _
    rw [← hi, hm, he]; rfl
  · intro k x k0 kn hx hr
    have hx : TM.steps trans k (mirrorCfg id e) = some x := hx
    rw [hm] at hx
    obtain ⟨y, h3, h4⟩ := Option.map_eq_some_iff.mp hx
    subst h4
    exact hn k y k0 kn h3 hr
"""
CERT = """namespace {name}

{defs}

def cert : Cert St where
  a := {a}
  b := {b}
  gl := gramsL
  gr := gramsR
  conf q h := match q, h with
{conf}

{oks}

theorem cert_ok : ∀ q, cert.check {tab} .{home} q = true
{arms}

{starts}

end {name}"""
OK = "set_option maxRecDepth 100000 in\ntheorem ok{q} : cert.check {tab} .{home} .{q} = true := by decide +kernel"
START = "set_option maxRecDepth 100000 in\ntheorem {} : cert.start {} .{} {} {} {} = true := by decide +kernel"


def certificate(kind, tm, home, mirror):
    A, B = SIZE[kind]
    seen, far = closure(lambda s: far_ok(kind, s), lambda s: near_ok(kind, s), kind == "any", A, B, rules(tm, mirror),
                        "ABCDEF".index(home))
    tab = "mirrored" if mirror else "trans"
    defs = [wrap("gramsL", tree(far[0])), wrap("gramsR", tree(far[1]))]
    by = collections.defaultdict(lambda: collections.defaultdict(set))
    for q, h, l, r in seen:
        by[q, h][r].add(l)
    cases = []
    for (q, h), d in sorted(by.items()):
        name = f"conf{chr(65 + q)}{h}"
        defs.append(wrap(name, tree(d)))
        cases.append(f"    | .{chr(65 + q)}, {'true' if h else 'false'} => {name}")
    K = kind.capitalize()
    starts = [START.format("cert_start", tab, home, "true", "near" + K, "far" + K)]
    if kind == "any":
        starts.append(START.format("cert_blank", tab, "A", "false", "zeros", "zeros"))
    return f"{len(seen):,}", CERT.format(
        name="Cert" + K, defs="\n\n".join(defs), a=A - 1, b=B - 1, tab=tab, home=home,
        conf="\n".join(cases + ([] if len(by) == 12 else ["    | _, _ => .e"])),
        oks="\n\n".join(OK.format(q=q, tab=tab, home=home) for q in "ABCDEF"),
        arms="\n".join(f"  | .{q} => ok{q}" for q in "ABCDEF"), starts="\n\n".join(starts))


def write(tm):
    home, mirror = MACHINES[tm]
    lean = os.path.join(HOLD, tm, "lean")
    ns = re.search(r"^namespace (\S+)", open(os.path.join(lean, "Machine.lean")).read(), re.M)[1]
    sizes, certs = zip(*(certificate(k, tm, home, mirror) for k in SIZE))
    head = HEAD.format(tm=tm, size=" and ".join(sizes) + " situations", ns=ns, home=home,
                       side="right" if mirror else "left", beyond="to the right" if mirror else "to the left",
                       word="read to the left" if mirror else "to the right")
    rows = [f"  | .{'ABCDEF'[q]}, {'true' if h else 'false'} => "
            + (f"some ({'true' if r[0] else 'false'}, .{r[1]}, .{'ABCDEF'[r[2]]})" if r else "none")
            for q, two in enumerate(rules(tm, mirror)) for h, r in enumerate(two)]
    text = (head + (MIRROR.format(rows="\n".join(rows)) if mirror else "") + "\n\n".join(certs)
            + (MIRROR_END.replace("HOME", home) if mirror else PLAIN_END) + f"\nend {ns}\n")
    open(os.path.join(lean, "FourOnes.lean"), "w").write(text)
    print(tm, " and ".join(sizes), "situations,", f"{len(text):,} characters")


if __name__ == "__main__":
    for tm in sys.argv[1:] or MACHINES:
        write(tm)
