"""Write lean/Steps_start.lean: the first step of a rebuild.  At a V = 0 moment the down-counter is n + 1 digits 0
((11)^(n+1) before the sentinel 1 and a blank cell) and the walk starts on the bare counter (suffix '').  One pass of 8n + c steps:

    header 0110111:  N -> N + 1, suffix 0, V = 1^(n+1), header 0110101
    header 0110101:  low digit 0: N -> N >> 1, suffix 1000, V = 0 1^(n+1), header 0110111
                     low digit 1: N -> (N >> 1) + 1, suffix 0000, V = 1^(n+2), header 0110111

(N + 1 is written for the rest 1^s 0 X as 0^s 1 X.)  Each is a symtm lemma on the counters' blocks with s and n
symbolic, restated in the encoding of StepKit.

usage: python3 gen_start.py    (writes ../lean/Steps_start.lean)
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_fam as GF, symglue as G
from bbtools.symtm import Rep, Ctx, Lin, Config

M = GF.M
P = G.S.parse_lin
W = lambda b: tuple(int(ch) for ch in GF.UW(b))
H = {0: [0, 1, 1, 0, 1, 0, 1], 1: [0, 1, 1, 0, 1, 1, 1]}
SIMP = ("encU, encV, encU_append, encV_append, encU_replicate, encV_replicate, dU, dV, hdr0, hdr1, app, "
        "List.cons_append, List.nil_append, List.append_assoc, List.append_nil, rep_zero_cons, rep_succ, rep_zero")


def right(h, run, tail=(1,)):
    """header h, then V as runs (bit, Lin) low first, then the sentinel 1 (and the cells in tail after it)"""
    out = list(H[h])
    for b, n in run:
        w = (0, 1) if b else (1, 1)
        out += [Rep(w, n)] if not n.is_const() else list(w) * n.k
    return out + list(tail) + [Ctx("R")]


CASES = [
    # name, header in, left tokens in (top to bottom after L), Lean rest in, suffix out (reading order),
    # Lean rest out, header out, V runs out, Lean V out
    ("step_start_h7", 1, [W(0), Rep(W(1), P("s"))], "rf s true ++ false :: X", [0], "rf s false ++ true :: X",
     0, [(True, P("n+1"))], "rf (n + 1) true"),
    ("step_start_h5_0", 0, [W(0)], "false :: X", [1, 0, 0, 0], "X", 1, [(False, P("1")), (True, P("n+1"))], "false :: rf (n + 1) true"),
    ("step_start_h5_1", 0, [W(0), Rep(W(1), P("s")), W(1)], "true :: (rf s true ++ false :: X)", [0, 0, 0, 0],
     "rf s false ++ true :: X", 1, [(True, P("n+2"))], "rf (n + 2) true"),
]


def lean_list(cells_reading):
    """suffix cells in reading order (top to bottom) -> the list `app` takes (nearest the head first)"""
    return "[" + ", ".join("true" if c else "false" for c in reversed(cells_reading)) + "]"


def main():
    out = [GF.HEAD]
    for name, hin, lin, rin, suf, rout, hout, vrun, vlean in CASES:
        st = Config([Ctx("L")] + [x for t in lin for x in (list(t) if isinstance(t, tuple) else [t])] + [0, 0], 3,
                    right(hin, [(False, P("n+1"))], (1, 0)))
        endl = [Ctx("L")]
        # the rest out, top to bottom: the word above the run, then the run, then the suffix
        if rout == "X":
            pass
        elif "rf s false" in rout:
            endl += [*W(1), Rep(W(0), P("s"))]
        en = Config(endl + suf + [0, 0], 3, right(hout, vrun))
        txt, n = G.prove_enc(M, f"{name}_p", st, en, doc=f"{name}: the pass.", max_seg=30)
        out.append(txt)
        hn = lambda h: "hdr0" if h == 0 else "hdr1"
        vs = sorted(st.vars() | en.vars())
        binders = " ".join(f"({v} : Nat)" for v in vs)
        out.append(f"/-- The first step of a rebuild from header {''.join(map(str, H[hin]))} (see py/gen_start.py). -/")
        out.append(f"theorem {name} {binders} (X : List Bool) (Ltop : Tape) (R0 : Tape) :")
        out.append(f"    Reach ⟨cons false (cons false (encU ({rin}) Ltop)), app {hn(hin)} (encV (rf (n + 1) false) (cons true (cons false R0))), .D⟩")
        out.append(f"      ⟨cons false (cons false (app {lean_list(suf)} (encU ({rout}) Ltop))), app {hn(hout)} (encV ({vlean}) (cons true R0)), .D⟩ :=")
        out.append(f"  reach_congr ({name}_p {' '.join(vs)} (encU X Ltop) R0) (by simp only [{SIMP}]) (by simp only [{SIMP}])")
        out.append("")
    out.append("end H49767\n")
    with open(os.path.join(HERE, "..", "lean", "Steps_start.lean"), "w") as f:
        f.write("\n".join(out))


if __name__ == "__main__":
    main()
