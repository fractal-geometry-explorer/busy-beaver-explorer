"""Write lean/CrossW.lean: the lemmas of Cross.lean (py/gen_cross.py, split into cases of their run lengths) restated
on bit lists: the up-counter A, the top part T of the old counter (below the junction), the down-counter v.

usage: python3 gen_crossw.py > ../lean/CrossW.lean
"""
import os, sys, json, collections
HERE = os.path.dirname(os.path.abspath(__file__))
man = json.load(open(os.path.join(HERE, "cross_manifest.json")))
fams = collections.OrderedDict()
for base, nm, cs in man:
    fams.setdefault(base, []).append((nm, [tuple(c) for c in cs]))

HK = {"00": "hdr0", "10": "hdr2"}
SK = {"00": "[false, true, false]", "10": "[false, false, false]"}
B = {0: "false", 1: "true"}
K1 = lambda T: f"(cons true (encU ({T}) blank))"
R1 = "(cons true blank)"
STMT = {}   # base -> (binders, start, end, lemma args (L, R) )
STMT["st_eat1"] = ("(N : List Bool) (n : Nat)", f"tcfg hdr3 N (rf n false) blank {R1}",
                   f"tcfg hdr0 [] (rf n true) {K1('N')} {R1}", "(encU N blank)")
STMT["st_eat0"] = ("(k : Nat) (T : List Bool) (n : Nat)", f"tcfg hdr2 (rf k true ++ false :: T) (rf n false) blank {R1}",
                   f"tcfg hdr0 (rf (k + 1) false) (rf n true) {K1('T')} {R1}", "(encU T blank)")
STMT["st_copy0"] = ("(k : Nat) (T : List Bool) (n : Nat)", f"tcfg hdr0 (rf k true ++ false :: T) (rf n false) blank {R1}",
                    f"tcfg hdr2 (rf k false) (rf n true ++ [true]) (Jt T) {R1}", "(encU T blank)")
STMT["st_copy1"] = ("(k z : Nat) (T : List Bool) (n : Nat)",
                    f"tcfg hdr1 (rf k true ++ false :: rf z false ++ true :: T) (rf n false) blank {R1}",
                    f"tcfg hdr3 (rf k false ++ true :: rf z false) (rf n true ++ [true]) (Jt T) {R1}", "(encU T blank)")
for f in ("00", "10"):
    for x in (0, 1):
        STMT[f"cr_odd_{f}_{x}"] = ("(i j z : Nat) (T2 v : List Bool) (R : Tape)",
            f"tcfg {HK[f]} (true :: dbl i true) v {K1(f'{B[x]} :: rf j true ++ false :: rf z false ++ true :: T2')} R",
            f"tcfg {'hdr1' if x else 'hdr0'} (rf j false ++ true :: rf z false) ({B[x]} :: trp i true ++ {SK[f]} ++ v) (Jt T2) R",
            "(encU T2 blank) (encV v R)")
    STMT[f"cr_a_{f}"] = ("(i : Nat) (T2 v : List Bool) (R : Tape)",
        f"tcfg {HK[f]} (dbl i true) v {K1('false :: true :: T2')} R",
        f"tcfg hdr2 [] (trp i true ++ {SK[f]} ++ v) {K1('T2')} R", "(encU T2 blank) (encV v R)")
    STMT[f"cr_b_{f}"] = ("(i z : Nat) (T2 v : List Bool) (R : Tape)",
        f"tcfg {HK[f]} (true :: true :: dbl i true) v {K1('false :: false :: rf z false ++ true :: T2')} R",
        f"tcfg hdr2 (true :: rf z false) (false :: trp i true ++ true :: true :: {SK[f]} ++ v) {K1('T2')} R",
        "(encU T2 blank) (encV v R)")
    for y in (0, 1):
        STMT[f"cr_cd_{f}_{y}"] = ("(i j z : Nat) (T2 v : List Bool) (R : Tape)",
            f"tcfg {HK[f]} (dbl i true) v {K1(f'true :: {B[y]} :: rf j true ++ false :: rf z false ++ true :: T2')} R",
            f"tcfg {'hdr2' if y else 'hdr3'} (rf j false ++ true :: rf z false) (false :: trp i true ++ {SK[f]} ++ v) (Jt T2) R",
            "(encU T2 blank) (encV v R)")
STMT["cr_b0_00"] = ("(z : Nat) (T2 v : List Bool) (R : Tape)",
    f"tcfg hdr0 [] v {K1('false :: false :: rf z false ++ true :: T2')} R",
    f"tcfg hdr2 (true :: rf z false) (true :: false :: false :: v) {K1('T2')} R", "(encU T2 blank) (encV v R)")
STMT["cr_b0_10_odd"] = ("(z : Nat) (T2 v : List Bool) (R : Tape)",
    f"tcfg hdr2 [] (true :: v) {K1('false :: false :: rf z false ++ true :: T2')} R",
    f"tcfg hdr2 (true :: rf z false) (true :: true :: true :: false :: v) {K1('T2')} R", "(encU T2 blank) (encV v R)")
STMT["cr_b0_10_even"] = ("(m z : Nat) (T2 v : List Bool) (R : Tape)",
    f"tcfg hdr2 [] (rf (m + 1) false ++ true :: v) {K1('false :: false :: rf z false ++ true :: T2')} R",
    f"tcfg hdr2 (true :: rf z false) (true :: true :: true :: rf (m + 1) true ++ false :: v) {K1('T2')} R",
    "(encU T2 blank) (encV v R)")

SIMP = ("tcfg, Jt, encU, encV, encU_append, encV_append, encU_rf, encV_rf, encU_dbl, encV_trp, dU, dV, app, hdr0, hdr1, "
        "hdr2, hdr3, List.cons_append, List.nil_append, List.append_assoc, List.singleton_append, List.replicate_zero, List.replicate_succ, rep_succ_r, rep_zero")


def tree(variants, depth, ind):
    """nested rcases over the split variables, in the order the splits were made"""
    if len(variants) == 1 and len(variants[0][1]) == depth:
        return [(ind, variants[0][0])]
    var = variants[0][1][depth][0]
    out = [(ind, f"rcases {var} with _ | {var}")]
    for c in (0, 1):
        sub = [v for v in variants if v[1][depth] == (var, c)]
        t = tree(sub, depth + 1, ind + 2)
        out.append((ind, "·"))
        out += t
    return out


def lemma_args(nm):
    import re
    return None


HEAD = """import Cross
import JunctionPhase

/-!
# The starts and crossings of the reading, on bit lists

Written by `py/gen_crossw.py` from the lemmas of `Cross.lean` (`py/gen_cross.py`); do not edit.  `K1`-configurations
`tcfg H A v (cons true (encU T blank)) R` have the junction `1` between the top part `T` and the up-counter `A`;
`Jt T` is the junction `10` (JunctionPhase.lean).
-/

namespace H14216

open TM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

local notation "rf" => List.replicate

/-- `2 i` copies of `b`. -/
def dbl (i : Nat) (b : Bool) : List Bool := rf (2 * i) b

/-- `3 i` copies of `b`. -/
def trp (i : Nat) (b : Bool) : List Bool := rf (3 * i) b

theorem encU_rf2 (b : Bool) (L : Tape) : ∀ i : Nat, encU (rf (2 * i) b) L = rep i (dU b ++ dU b) L
  | 0 => rfl
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, encU, encU, encU_rf2 b L i,
      rep_succ, ← app_app]

theorem encU_dbl (i : Nat) (b : Bool) (L : Tape) : encU (dbl i b) L = rep i (dU b ++ dU b) L := encU_rf2 b L i

theorem encV_rf3 (b : Bool) (R : Tape) : ∀ i : Nat, encV (rf (3 * i) b) R = rep i (dV b ++ dV b ++ dV b) R
  | 0 => rfl
  | i + 1 => by
    rw [show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, List.replicate_succ,
      encV, encV, encV, encV_rf3 b R i, rep_succ, ← app_app, ← app_app]

theorem encV_trp (i : Nat) (b : Bool) (R : Tape) : encV (trp i b) R = rep i (dV b ++ dV b ++ dV b) R := encV_rf3 b R i

ROTS
"""

def rots():
    words = [[0, 0, 1], [0, 0, 1, 0, 0, 1], [0, 1], [0, 1, 0, 1, 0, 1], [1, 1], [0, 0, 0]]
    seen, out, names = set(), [], []
    for w0 in words:
        for r in range(len(w0)):
            w = w0[r:] + w0[:r]
            a = w[-1]; w2 = [a] + w[:-1]
            key = tuple(w)
            if key in seen: continue
            seen.add(key)
            nm = "rotw_" + "".join(map(str, w))
            L = lambda x: "[" + ", ".join("true" if c else "false" for c in x) + "]"
            bb = "true" if a else "false"
            out.append(f"theorem {nm} (n : Nat) (s : Tape) : cons {bb} (rep n {L(w)} s) = rep n {L(w2)} (cons {bb} s) :=\n"
                       f"  rep_rotate n [{bb}] {L(w)} {L(w2)} rfl s\n")
            names.append(nm)
    return "\n".join(out), names


if __name__ == "__main__":
    import re
    cross = "".join(open(os.path.join(HERE, "..", "lean", f"Cross{i}.lean")).read() for i in (1, 2))
    sig = {m.group(1): m.group(2) for m in re.finditer(r"^theorem (\w+) \(([^)]*?) : Nat\)", cross, re.M)}
    rt, rn = rots()
    SIMP2 = SIMP + ", " + ", ".join(rn)
    print(HEAD.replace("ROTS", rt))
    for base, vs in fams.items():
        binders, st, en, ctx = STMT[base]
        name = base + "_w"
        print(f"theorem {name} {binders} :\n    Reach ({st})\n      ({en}) := by")
        for ind, line in tree(vs, 0, 2):
            if line.startswith(("rcases", "·")):
                print(" " * ind + line); continue
            args = sig.get(line, "").split()
            print(" " * ind + f"exact reach_scongr ({line} {' '.join(args)} {ctx}) (by simp only [{SIMP2}]) (by simp only [{SIMP2}])")
        print()
    print("end H14216")
