"""Write lean/Atm.lean for a hole-wandering machine: the pieces of a round (proved along the symbolic run by
bbtools.symtm), the arithmetic machine `next` on (stack of pair runs, blocks), its soundness (`next_sound`: every
move is a run of the Turing machine) and the reduction `no_halt_of_atm`.  The arithmetic part is the template
atm_body.lean.in with the machine's constants filled in; the states after 10^4 and 10^7 moves come from atm.py.

With `fast` it writes lean/AtmFast.lean instead (template atm_fast.lean.in): the plain gliders of a run taken
together, proved to be moves of `next`, and longer evaluations; the states they reach come from atm.cpp (compiled
here with g++), which makes the same moves.

usage (from the repo root):  python3 tools/py/g13/atm/atmlean.py <machine> > holdouts/<machine>/lean/Atm.lean
                             python3 tools/py/g13/atm/atmlean.py <machine> fast > holdouts/<machine>/lean/AtmFast.lean
                             python3 tools/py/g13/atm/atmlean.py <machine> roundmap > holdouts/<machine>/lean/RoundMap.lean"""
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", ".."))
import atm                                              # noqa: E402
from bbtools.symtm import prove, rules_file             # noqa: E402


def pieces(m, P):
    twin = P['cross_min'] == 2
    return [
        ("a_open", "L 0 E> 0 1 R", "L 1 0 C> 1 R", "A sub-round opens on a left part ending in 0."),
        ("a_open0", "0^inf E> 0 1 R", "0^inf 1 0 C> 1 R", "A round opens at the left end."),
        ("a_sweep", "L C> (11)^n R", "L (10)^n C> R", "The sweep: each `1 1` becomes a pair `1 0`."),
        (("a_cross", "L C> 1 0 1 1 R", "L 0 1 0 C> 1 R",
          "The sweep crosses a hole after an odd stretch (the next block has at least two cells; on a single cell "
          "this machine halts).") if twin else
         ("a_cross", "L C> 1 0 1 R", "L 0 1 0 C> R", "The sweep crosses a hole after an odd stretch.")),
        ("a_land", "L 1 0 1 0 C> 0 1^c+3 0 R", "L 1 E> 0 1^c+3 0 1 1 1 R",
         "The sweep ends on an even stretch: the glider crosses the next block and fills the hole after it."),
        ("a_evenend", "L 1 0 1 0 1 0 1 0 C> 0^inf", "L 1 E> 0 1 0 1 1 1 1 1 1 0^inf",
         "An even stretch at the right end."),
        (("a_oddend", "L 1 0 1 0 C> 1 0^inf", "L 1 E> 0 1 1 1 1 0 1 1 1 0^inf", "An odd stretch at the right end.")
         if twin else
         ("a_oddend", "L 1 0 C> 1 0^inf", "L 1 E> 0 1 1 1 0 1 1 1 0^inf", "An odd stretch at the right end.")),
        ("a_pop", "L 0 1^k 0 1 E> 0 1^p+2 0 1 R", "L E> 0 1^k+p+2 0 1 1 1 1 R", "The glider step."),
        ("a_pop1", "L 0 1^k 0 1 E> 0 1 0 1 R", "L E> 0 1^k+1 0 1 1 1 1 R",
         "The glider step on a first block of one cell."),
        ("a_landm", "L 0 1 0 C> 0 1^c+3 0 R", "L E> 0 1^c+3 0 1 1 1 R",
         "The landing with one pair behind the head (the general form of `a_land`)."),
        ("a_landm1", "L 0 1 0 C> 0 1 0 R", "L E> 0 1 0 1 1 1 R", "The landing on a block of one cell."),
        ("a_landm2", "L 0 1 0 C> 0 1 1 0 R", "L E> 0 1 1 0 1 1 1 R", "The landing on a block of two cells."),
        ("a_end5", "L 0 1 0 1 0 1 0 C> 0^inf", "L E> 0 1 0 1 1 1 1 1 1 0^inf",
         "An even stretch of four cells at the right end, after a crossing (a last block of 5)."),
        ("a_end1", "L 1 0 1 0 0 1 0 C> 0^inf", "L 1 E> 0 1 1 1 1 0 1 1 1 0^inf",
         "An empty stretch at the right end, after a crossing (a last block of one cell)."),
        ("a_three", "L 0 1 0 1 1 1 E> 0 1 R", "L E> 0 1 0 1 1 1 0 1 R", "Three 1s in a row: a block of 3 appears."),
        ("a_three2", "L 0 1 1 0 1 1 1 E> 0 1 R", "L E> 0 1 1 0 1 1 1 0 1 R", "Three 1s in a row after a seam."),
        ("a_three0", "0^inf 1 1 1 E> 0 1^p+1 0 R", "0^inf E> 0 1 1 1 0 1^p+4 0 R", "Three 1s in a row at the left end."),
        ("a_end3", "L 0 1 0 1 0 1 0 0 1 0 1 0 C> 0^inf", "L 0 1 E> 0 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "An even stretch of two cells at the right end, after a crossing (a last block of 3)."),
        ("a_end3s", "L 1 1 0 1 0 1 0 0 1 0 1 0 C> 0^inf", "L 1 1 E> 0 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "A last block of 3 when the run under the mark has three pairs on a seam."),
        ("a_end3_2end", "0^inf 1 0 1 0 0 1 0 1 0 C> 0^inf", "0^inf E> 0 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "A last block of 3 when the bottom run under the mark has two pairs."),
        ("a_end3_2mark", "L 0 1 0 1 0 0 1 0 1 0 C> 0^inf", "L E> 0 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "A last block of 3 when the run under the mark has two pairs on a mark."),
        ("a_end3_2seam", "L 1 0 1 1 0 1 0 0 1 0 1 0 C> 0^inf", "L 1 E> 0 1 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "A last block of 3 when the run under the mark has two pairs on a seam."),
        ("a_end3_2seam_end", "0^inf 1 1 0 1 0 0 1 0 1 0 C> 0^inf", "0^inf E> 0 1 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "The same on an empty bottom run."),
        ("a_end3_2seam_mark", "L 0 1 1 0 1 0 0 1 0 1 0 C> 0^inf", "L E> 0 1 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "The same on an empty run over a mark."),
        ("a_end3_1end", "0^inf 1 0 0 1 0 1 0 C> 0^inf", "0^inf E> 0 1 1 1 1 1 1 1 1 1 0 1 1 1 0^inf",
         "A last block of 3 when the bottom run under the mark has one pair."),
        ("a_end3_1seam", "L 1 0 1 0 1 1 0 0 1 0 1 0 C> 0^inf", "L 1 E> 0 1 0 1 1 1 0 1 1 1 1 1 1 0^inf",
         "A last block of 3 when the run under the mark has one pair on a seam."),
        ("a_end3_1seam_end", "0^inf 1 0 1 1 0 0 1 0 1 0 C> 0^inf", "0^inf E> 0 1 0 1 1 1 0 1 1 1 1 1 1 0^inf",
         "The same on the last pair of the bottom run."),
        ("a_end3_1seam_mark", "L 0 1 0 1 1 0 0 1 0 1 0 C> 0^inf", "L E> 0 1 0 1 1 1 0 1 1 1 1 1 1 0^inf",
         "The same on a last pair over a mark."),
        ("a_end3_1seam_end0", "0^inf 1 1 0 0 1 0 1 0 C> 0^inf", "0^inf E> 0 1 1 1 0 1 1 1 1 1 1 1 1 1 0^inf",
         "The same on an empty bottom run."),
        ("a_split", "L 0 1 0 1 1 E> 0 1^p+1 0 1 R", "L E> 0 1 0 1^p+4 0 1 R", "The split."),
        ("a_split2", "L 0 1 1 0 1 1 E> 0 1^p+1 0 1 R", "L E> 0 1 1 0 1^p+4 0 1 R",
         "The split on a run of one pair over a seam."),
        ("a_split0", "L 0 1 0 1 0 1 0 0 1 1 E> 0 1^p+1 0 1 R", "L 0 1 E> 0 1 0 1^p+7 0 1 R",
         "The split on a run of no pair over a mark."),
        ("a_end0", "0^inf 1 1 E> 0 1^p+2 0 1 R", "0^inf E> 0 1^p+5 0 1 1 1 1 R",
         "A seam with no pair left at the left end."),
        ("a_end01", "0^inf 1 1 E> 0 1 0 1 R", "0^inf E> 0 1 1 1 1 0 1 1 1 1 R",
         "A seam with no pair left at the left end, on a first block of one cell."),
    ]


def lean_state(S, frame, B):
    sep = {'B': '.bot', 'M': '.mark', 'S': '.seam'}
    st = ", ".join("(%d, %s)" % (n, sep[s]) for n, s in reversed(S))
    return "⟨[%s], %s, [%s]⟩" % (st, "true" if frame else "false", ", ".join(map(str, B)))


def lean_bools(B):
    out = []
    for b in B:
        out += ["false"] + ["true"] * b
    return "[" + ", ".join(out) + "]"


FASTK, FASTN, FASTPARTS = 10**5, 10**8, 4


def sci(x):
    e = len(str(x)) - 1
    return "%.2f·10^%d" % (x / 10**e, e)


def fast(m, P):
    """lean/AtmFast.lean; the states after FASTK and FASTN moves of `fast` are computed by atm.cpp"""
    idx = list(atm.MACHINES).index(m)
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "atm")
        subprocess.run(["g++", "-O2", "-o", exe, os.path.join(HERE, "atm.cpp")], check=True)
        sub = dict(MACHINE=m)
        # the kernel run is checked in FASTPARTS pieces: one `decide +kernel` over all of it needs too much memory
        part = FASTK // FASTPARTS; mids = ["start"]; chunks = []
        for i in range(1, FASTPARTS + 1):
            out = subprocess.run([exe, str(idx), str(10**15), "0", str(part * i)], check=True, capture_output=True,
                                 text=True).stdout.splitlines()
            mids.append([x for x in out if x.startswith("LEAN ")][0][5:])
            chunks.append("theorem fast_kernel_%d : iterF %d %s = some %s := by decide +kernel\n"
                          % (i, part, mids[i - 1], mids[i]))
        sub["FASTKCHUNKS"] = "\n".join(chunks).rstrip("\n")
        lines = []
        for i in range(2, FASTPARTS + 1):
            prev = "fast_kernel_1" if i == 2 else "h%d" % (i - 1)
            sm = " + ".join([str(part)] * i)
            if i < FASTPARTS:
                lines.append("  have h%d : iterF (%s) start = some %s := by\n"
                             "    rw [iterF_add _ _ _ _ %s]; exact fast_kernel_%d" % (i, sm, mids[i], prev, i))
            else:
                lines.append("  rw [show %d = %s from rfl, iterF_add _ _ _ _ %s]\n  exact fast_kernel_%d"
                             % (FASTK, sm, prev, i))
        sub["FASTKPROOF"] = "\n".join(lines)
        for tag, k in (("K", FASTK), ("N", FASTN)):
            out = subprocess.run([exe, str(idx), str(10**15), "0", str(k)], check=True, capture_output=True,
                                 text=True).stdout.splitlines()
            st = [x for x in out if x.startswith("LEAN ")][0][5:]
            rd, steps = [x for x in out if x.startswith("after ")][0].replace(",", "").split()[4::2]
            sub["FSTATE" + tag] = st
            sub["FAST%sNOTE" % tag] = ("round {:,} of the run, machine step {} by the step counts of `atm.py` "
                                       "(tested, not proved)".format(int(rd), sci(int(steps))))
            sub["FAST" + tag] = str(k)
    body = open(os.path.join(HERE, "atm_fast.lean.in")).read()
    for k in sorted(sub, key=len, reverse=True):
        body = body.replace(k, sub[k])
    sys.stdout.write(body.replace("namespace NS", "namespace " + P['ns']).replace("end NS", "end " + P['ns']))


def main():
    m = sys.argv[1]; P = atm.MACHINES[m]; ns = P['ns']
    if sys.argv[2:] == ["fast"]:
        return fast(m, P)
    if sys.argv[2:] == ["roundmap"]:
        import roundfit
        import roundproof
        body = open(os.path.join(HERE, "atm_roundmap.lean.in")).read()
        gen = "\n".join(x[3] for x in roundproof.all_branches(P, lambda B: roundfit.round1(P, B)) if x[3])
        return sys.stdout.write(body.replace("MACHINE", m).replace("namespace NS", "namespace " + ns)
                                .replace("end NS", "end " + ns).replace("GENERATED\n", gen))
    ths = [prove(m, name, a, b, doc=doc, rotate=True)[0] for name, a, b, doc in pieces(m, P)]
    # one piece is a long concrete run (85 steps): its `rfl` needs a deeper recursion limit
    ths = ["set_option maxRecDepth 4000 in\n" + t if "theorem a_end3_1end " in t else t for t in ths]
    head = rules_file("Machine", ns, ths,
                      f"The round of {m} as arithmetic: the pieces, the arithmetic machine and the reduction.  "
                      "Generated by `tools/py/g13/atm/atmlean.py`; do not edit by hand.")
    body = open(os.path.join(HERE, "atm_body.lean.in")).read()
    sub = dict(ODDLOSS=str(P['odd_loss']), ODDBLOCKS="[%d, %d]" % P['odd_blocks'], ODDSTEPS="35",
               CROSSMIN=str(P['cross_min']), STARTBLOCKS="[%s]" % ", ".join(map(str, atm.START[2])),
               STARTSTEPS=str(atm.START_STEPS), STARTLIST=lean_bools(atm.START[2]),
               STATE4=lean_state(*atm.moves(P, 10**4)), STATE7=lean_state(*atm.moves(P, 10**7)))
    for k, v in sub.items():
        body = body.replace(k, v)
    body = body.replace("end NS", "end " + ns)
    i = head.rindex("end " + ns)
    sys.stdout.write(head[:i] + body.lstrip("\n"))


if __name__ == "__main__":
    main()
