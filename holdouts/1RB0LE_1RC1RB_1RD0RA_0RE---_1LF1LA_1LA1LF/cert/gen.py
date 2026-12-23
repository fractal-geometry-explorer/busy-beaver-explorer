#!/usr/bin/env python3
"""gen.py DATADIR OUTDIR A B [A B ...]: Lean modules for the segment theorems of the certificate.
gen.py DATADIR OUTDIR final X0 X1 ... Xn: the module Final.lean, which chains the segments X0..X1, ..., X(n-1)..Xn
(X0 = 0) and adds the last stretch from the packed state at Xn (lean/Tail.lean): `theorem halts : HaltsFromBlank`.

For each boundary X a module BX.lean (the packed state at list step X, from DATADIR/c_X.st/.u/.s made by canon.py;
B0 is the start of the run), and for each segment A B a module SA.lean with
    theorem seg_A : segRun par N H_A H2_A B_A = some B_B := by native_decide
where the hints are DATADIR/h_A.bin (c/jump.cpp, HINT) and DATADIR/h2_A.bin (c/pv.cpp, HINT2)."""
import sys, os

PAR = dict(muT=256, loX=600, hiX=1200, sLo=2048, sChunk=2048, blkSteps=300, blkSweeps=128, mu0=512,
           D=524288, per=131072, rnd=65536)

def lst(s): return '[' + ', '.join('true' if c == '1' else 'false' for c in s) + ']'
def b(x): return 'true' if x == '1' else 'false'

def boundary(data, out, X):
    if X == 0:
        body = "def B0 : PS := P0\n"
    else:
        L = open(f"{data}/c_{X}.st").read().split('\n')
        kind, p, r = L[0].split()
        st = {'T': f".T {lst(L[1])} {b(p)} [] {b(r)}", 'T2': f".T2 {lst(L[1])} {lst(L[2])} {b(p)} [] {b(r)}",
              'EO': f".EO {lst(L[1])} none {b(p)}", 'EOZ': f".EO {lst(L[1])} (some {lst(L[2])}) {b(p)}"}[kind]
        body = (f"def B{X} : PS :=\n  {{ st := {st},\n    m := {L[3]}, u := nat_file% \"{data}/c_{X}.u\" 0,\n"
                f"    k := {L[4]}, sN := nat_file% \"{data}/c_{X}.s\" 0 }}\n")
    open(f"{out}/B{X}.lean", 'w').write(f"import CertLit\nimport Chain\n\nnamespace H58953\n\n/-- The packed list state after {X} list steps. -/\n{body}\nend H58953\n")

def segment(data, out, A, B):
    par = ', '.join(f"{k} := {v}" for k, v in PAR.items())
    open(f"{out}/S{A}.lean", 'w').write(f"""import B{A}
import B{B}

namespace H58953

def H_{A} : Nat := nat_file% "{data}/h_{A}.bin" 16
def H2_{A} : Nat := nat_file% "{data}/h2_{A}.bin" 16
def par_{A} : Par := {{ {par} }}

/-- List steps {A} to {B}, evaluated by compiled code. -/
theorem seg_{A} : segRun par_{A} {B - A} H_{A} H2_{A} B{A} = some B{B} := by native_decide

theorem reach_{A} : Reach {B - A} (absP B{A}) (absP B{B}) := reach_seg _ _ _ _ _ _ seg_{A}

end H58953
""")

def final(data, out, xs):
    imp = ''.join(f"import S{A}\n" for A in xs[:-1])
    L = [f"theorem reach_to_{xs[1]} : Reach {xs[1]} (absP P0) (absP B{xs[1]}) := reach_0\n"]
    for A, B in zip(xs[1:-1], xs[2:]):
        L.append(f"theorem reach_to_{B} : Reach {B} (absP P0) (absP B{B}) :=\n"
                 f"  (Reach.trans reach_to_{A} (reach_{A} : Reach ({B - A - 1} + 1) _ _) : Reach ({A} + ({B - A - 1} + 1)) _ _)\n")
    X = xs[-1]
    open(f"{out}/Final.lean", 'w').write(f"""{imp}import Tail

namespace H58953

{chr(10).join(L)}
/-- The last stretch from the list state after {X} list steps, evaluated by compiled code. -/
theorem tail_{X} : firstRun B{X} = true := by native_decide

/-- **1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF halts from blank tape.** -/
theorem halts : HaltsFromBlank := halts_of_chain {X} B{X} reach_to_{X} (tail_halts _ tail_{X})

end H58953

#print axioms H58953.halts
""")

def main():
    data, out = os.path.abspath(sys.argv[1]), sys.argv[2]
    if sys.argv[3] == 'final':
        os.makedirs(out, exist_ok=True)
        return final(data, out, [int(x) for x in sys.argv[4:]])
    xs = [int(x) for x in sys.argv[3:]]
    os.makedirs(out, exist_ok=True)
    for X in sorted(set(xs)): boundary(data, out, X)
    for A, B in zip(xs[0::2], xs[1::2]): segment(data, out, A, B)

main()
