"""Generate lean/EndRules.lean for 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- and its five rule-102 siblings: what the
rightward sweep does at each kind of defect of the group form, and the halting pattern of the end layer (README.md,
"The right-end layer").

usage (from the repository root):
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endrules.py > holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/lean/EndRules.lean
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endrules.py write    # all six machines' files

`write` writes the same rules for the five siblings (MACHINES of endlayer.py), each in its own states:
* 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---, 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---, 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---
  sweep rightward like this machine: their lean/EndRules.lean is generated from their own tables by the same symbolic
  runs, with the states E, A, B of the rules renamed to that machine's first-slot, second-slot and leftward states
  (`STATES`).  The theorem names are kept (`even_E` is the even group read in the first-slot state), so a statement
  about one machine's end layer reads the same for all six.
* 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE and 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE are mirrors of the second and the
  first of those (their lean/XorMirror.lean, `is_mirror`).  Their twin's EndRules.lean is copied into lean/P<id>/ and
  lean/EndMirror.lean carries every rule over with `mirror_steps` (the tape read right to left).

The tape just before a rightward sweep is in group form: groups `1 (01)^(m-1)` of m single 1s, normally followed by
`000`.  The sweep meets a group in state E (first slot of a pair) or A (second slot; the cells `0111` it wrote just
before are then on its left).  `Sweep.lean` has the normal case, m odd and `000` after it.  The rules here are the other
cases, each for every n: an even group, a group followed by only `00`, and a group touching the next one (`1 1`).
Each start configuration is given; the end is where the symbolic run (tools/py/bbtools/symtm.py) stops, just before
it would read an unknown cell.  `halt_even_touch` is proved from its rule and one more step by `rfl`.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
import bbtools.symtm as symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Config, Halted, NeedSplit, TouchContext, prove, rules_file, step, try_cross, try_rotate  # noqa: E402
from rules import MACHINE, run_to_edge  # noqa: E402

HOLD = os.path.normpath(os.path.join(HERE, "..", ".."))
# first-slot, second-slot and leftward-sweep state of the rules below (E, A, B here), for each machine sweeping this way
STATES = {MACHINE: "EAB",
          "1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---": "BCD",
          "1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---": "BCD",
          "1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---": "CDE"}
# mirrored machine: its twin above (its lean/XorMirror.lean proves `is_mirror` against that twin)
MIRRORS = {"1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE": "1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---",
           "1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE": "1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---"}


def rename(cfg, states):
    """`cfg` (in this machine's states E, A, B) with those states renamed to `states`."""
    return re.sub(r"\b([EAB])>", lambda x: states["EAB".index(x.group(1))] + ">", cfg)

RULES = [
    ('even_E',
     'L E> 1 (0101)^n 0 1 0 0 0 R',
     'An even group (2n+2 ones) read in E: the sweep turns back (B, going left).'),
    ('even_A',
     'L 0 1 1 1 A> 1 (0101)^n 0 1 0 0 0 R',
     'An even group read in A: it joins the block behind, and the sweep goes on in E, two cells off the 4-cell grid.'),
    ('gap2_E',
     'L E> 1 (0101)^n 0 0 R',
     'An odd group followed by only `00`, read in E: the sweep goes on in E, one cell off the grid, leaving a block `11`.'),
    ('gap2_A',
     'L 0 1 1 1 A> 1 (0101)^n 0 0 R',
     'An odd group followed by only `00`, read in A: the sweep turns back.'),
    ('touch_E',
     'L E> 1 (0101)^n 1 R',
     'An odd group touching the next group (`... 1 1 ...`), read in E: the sweep turns back.'),
    ('touch_A',
     'L 0 1 1 1 A> 1 (0101)^n 1 R',
     'An odd group touching the next group, read in A: the sweep goes on, the next group is read in C.'),
    ('even_block_B',
     'L 0 1 1 (11)^n B> 0 R',
     'Leftward sweep at a block of even length (made by `gap2_E`): B turns right again, in D.'),
]

HALT_START = 'L E> 1 (0101)^n 0 1 0 0 0 1 1 R'


def run_to_halt(machine, start, max_moves=20000):
    """The configuration of the symbolic run from `start` just before its halting step."""
    m = Machine.parse(machine)
    c = Config.parse(start)
    for _ in range(max_moves):
        last = c.copy()
        try:
            if try_cross(m, c) is None:
                c2 = c.copy()
                if try_rotate(c2) is not None and try_cross(m, c2) is not None:
                    c = c2
                    continue
                step(m, c)
        except Halted:
            return last
    raise RuntimeError(f"{start}: no halt after {max_moves} moves")


def _orig(name):
    return next(start for n, start, _ in RULES if n == name)


def namespace(machine):
    return re.search(r"^namespace (\S+)", open(os.path.join(HOLD, machine, "lean", "Machine.lean")).read(), re.M).group(1)


def gen(machine):
    """lean/EndRules.lean of `machine` (one of STATES)."""
    symtm.MAX_CARRY = 3
    st = STATES[machine]
    ns = namespace(machine)
    ths = []
    for name, start, text in RULES:
        start = rename(start, st)
        end = run_to_edge(machine, start)
        # name the states in the text as this machine's run does
        ren = dict(zip("EAB", st))
        ren[re.search(r"(\w)>", str(run_to_edge(MACHINE, _orig(name)))).group(1)] = re.search(r"(\w)>", str(end)).group(1)
        text = re.sub(r"(?<=\bin )[A-F]\b|(?<=\()[A-F](?=, going)|\b[A-F](?= turns right)",
                      lambda x: ren.get(x.group(0), x.group(0)), text)
        ths.append("set_option maxRecDepth 100000 in\n" + prove(machine, name, start, end, doc=f"{text}  `{start}` to `{end}`.",
                                                               rotate=True, count_first=True, max_seg=200)[0])
    hs = rename(HALT_START, st)
    last = run_to_halt(machine, hs)
    th, fin = prove(machine, "even_touch_run", hs, last, doc=f"The run of `halt_even_touch`: `{hs}` to `{last}`.",
                    rotate=True, count_first=True, max_seg=200)
    ths.append("set_option maxRecDepth 100000 in\n" + th)
    n_steps = fin.steps.lean()
    ths.append(f"""/-- The halting pattern of the end layer: an even group (2n+2 ones) read in {st[0]}, followed after its `000` by a single
1 that touches the next group, halts for every n (F reads a 1).  `{hs}`. -/
theorem halt_even_touch (n : Nat) (L R : Tape) :
    ∃ c, steps ({n_steps}) {symtm.cfg_term(Config.parse(hs))} = some c ∧ step c = none :=
  ⟨_, even_touch_run n L R, rfl⟩
""")
    doc = (f"Rules of {machine} at the defects of the group form and the halting pattern of the end layer, "
           "generated by `py/endrules.py`; do not edit by hand.")
    if machine != MACHINE:
        doc = (f"Rules of {machine} at the defects of the group form and the halting pattern of the end layer, "
               f"generated by `py/endrules.py` of {MACHINE}; do not edit by hand.  The theorem names are those of "
               f"that machine, whose states E, A, B are {st[0]}, {st[1]}, {st[2]} here (first slot, second slot, "
               "leftward sweep).")
    return rules_file("Machine", ns, ths, doc)


THM = re.compile(r"^theorem (\w+) \(n : Nat\) \(L R : Tape\) :\n    steps \((.*?)\) (⟨.*?⟩) = some (⟨.*?⟩) := by$", re.M)


def gen_mirror(machine, rules_text):
    """lean/EndMirror.lean of a mirrored machine, from its twin's EndRules.lean (`rules_text`)."""
    twin = MIRRORS[machine]
    ns, sns = namespace(machine), namespace(twin)
    P = "P" + sns[1:]
    st = STATES[twin]
    phi = re.search(r"def φx : \S+ → St\n((?:  \| \.\w => \.\w\n)+)",
                    open(os.path.join(HOLD, machine, "lean", "XorMirror.lean")).read()).group(1)
    phi = dict(re.findall(r"\.(\w) => \.(\w)", phi))
    out = [f"""import XorMirror
import {P}.EndRules

/-!
# The end layer of {machine}: the rules at the defects of the group form and the halting pattern (the rules of {twin}, in a mirror)

Generated by `py/endrules.py` of {MACHINE}; do not edit by hand.

{twin}'s `EndRules.lean` (its rules at the defects of the group form, generated from its table, with the theorem names of
{MACHINE}) is copied unchanged into `{P}/`.  `XorMirror.lean` proves that this machine's table is that table read in a
mirror with the states renamed by `φx` (`is_mirror`, `mirror_steps`), so every rule holds here with the two sides of the
tape exchanged: the sweep that meets the groups runs *leftward*, in {phi[st[0]]} (first slot of a pair) and {phi[st[1]]} (second slot),
and the sweep back runs rightward in {phi[st[2]]}.  Each theorem below is the twin's theorem of the same name for the mirror
image `mirrorCfg φx c` of its configurations (`mirror_cons`: the tape `⟨L, cons a R, q⟩` there is `⟨R, cons a L, φx q⟩`
here).  Kernel only.
-/

namespace {ns}

open TM
"""]
    n = 0
    for name, cnt, a, b in THM.findall(rules_text):
        n += 1
        out.append(f"""/-- `{sns}.{name}` in the mirror. -/
theorem {name}_mirror (n : Nat) (L R : Tape) :
    steps ({cnt}) (mirrorCfg φx ({a} : {sns}.Config)) = some (mirrorCfg φx ({b} : {sns}.Config)) := by
  rw [mirror_steps, {sns}.{name}]; rfl
""")
    assert n == len(RULES) + 1, n
    h = re.search(r"theorem halt_even_touch \(n : Nat\) \(L R : Tape\) :\n    ∃ c, steps \((.*?)\) (⟨.*?⟩) = some c", rules_text)
    out.append(f"""/-- **The halting pattern of the end layer, in the mirror** (`{sns}.halt_even_touch`): an even group read by the
leftward sweep in its first-slot state {phi[st[0]]}, followed (to its left) after its `000` by a single 1 that touches the next
group, halts for every n. -/
theorem halt_even_touch_mirror (n : Nat) (L R : Tape) :
    ∃ c, steps ({h.group(1)}) (mirrorCfg φx ({h.group(2)} : {sns}.Config)) = some c ∧ step c = none := by
  obtain ⟨c, h1, h2⟩ := {sns}.halt_even_touch n L R
  refine ⟨mirrorCfg φx c, ?_, ?_⟩
  · rw [mirror_steps, h1]; rfl
  · change TM.step {sns}.trans c = none at h2
    show TM.step trans (mirrorCfg φx c) = none
    rw [step_mirrorCfg {sns}.trans trans φx is_mirror c, h2]; rfl

end {ns}
""")
    return "\n".join(out)


def write():
    """Write the EndRules.lean (and EndMirror.lean) files of all six machines and add them to their lean/check.sh."""
    texts = {}
    for m in STATES:
        texts[m] = gen(m)
        put(os.path.join(HOLD, m, "lean", "EndRules.lean"), texts[m])
        add_check(m, ["EndRules.lean"])
    for m, twin in MIRRORS.items():
        P = "P" + namespace(twin)[1:]
        copy = re.sub(r"^import Machine$", f"import {P}.Machine", texts[twin], flags=re.M)
        put(os.path.join(HOLD, m, "lean", P, "EndRules.lean"),
            f"-- Copied by py/endrules.py of {MACHINE} from holdouts/{twin}/lean/EndRules.lean, imports renamed; "
            "do not edit by hand.\n" + copy)
        put(os.path.join(HOLD, m, "lean", "EndMirror.lean"), gen_mirror(m, texts[twin]))
        add_check(m, [f"{P}/EndRules.lean", "EndMirror.lean"])


def put(path, text):
    with open(path, "w") as fh:
        fh.write(text)
    print("wrote", os.path.relpath(path, HOLD))


def add_check(machine, files):
    chk = os.path.join(HOLD, machine, "lean", "check.sh")
    lines = open(chk).read().split("\n")
    i = max(k for k, l in enumerate(lines) if "tools/lean/check.sh ." in l)
    for f in files:
        if f" {f}" not in lines[i]:
            lines[i] += f" {f}"
    with open(chk, "w") as fh:
        fh.write("\n".join(lines))


def main():
    if sys.argv[1:] == ["write"]:
        write()
    else:
        sys.stdout.write(gen(MACHINE))


if __name__ == "__main__":
    main()
