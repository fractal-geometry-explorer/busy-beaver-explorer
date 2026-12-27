"""Record long accelerated runs in the machines' status.json files.

usage: python3 holdouts/accel_runs.py            apply holdouts/accel_runs.json to every machine it lists
       python3 holdouts/accel_runs.py MACHINE... apply only the runs of these machines
       python3 holdouts/accel_runs.py --check    exit 1 if some status.json is not what applying would give

holdouts/accel_runs.json lists runs made with the generic accelerators (tools/py/bbtools/rleaccel.py and its C++
port tools/c/rleaccel.cpp, both run-length coded block macro machines whose cycle jumps are used only after a
symbolic proof of the one-cycle rule; the F07 rope simulator rsim; and DeepMind's reductions, run by
tools/outside/run_maps.py). For each one this adds (or replaces) one
claim "No halt in the first ... steps (accelerated run, ...)", one fact on the explainer, and one closing sentence of
the index summary. A machine's file is marked "generated": false, since it is no longer what gen.py writes.
"""
import json
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TAG = "accelerated run"          # every title this script writes ends with "(accelerated run, ...)"
SUMMARY_RE = re.compile(r" ?Accelerated run: no halt in \S+ steps\.")

TOOLS = {
    "rleaccel.py": ("<code>tools/py/bbtools/rleaccel.py</code>", "python3 tools/py/bbtools/rleaccel.py {m} {K} {macro}"),
    "rleaccel.cpp": ("<code>tools/c/rleaccel.cpp</code>", "g++ -O2 -o rleaccel tools/c/rleaccel.cpp && ./rleaccel {m} {K}{b} {macro}"),
    "rleaccel_rec.py": ("<code>tools/py/bbtools/rleaccel_rec.py</code>", "python3 tools/py/bbtools/rleaccel_rec.py {m} {K}{b} --macro {macro}"),
    "rleaccel_reprobe.py": ("<code>tools/py/bbtools/rleaccel_reprobe.py</code>",
                            "python3 tools/py/bbtools/rleaccel_reprobe.py {m} --replay '{schedule}' --macro {macro}"),
    "rleaccel_auto.py": ("<code>tools/py/bbtools/rleaccel_auto.py</code>",
                         "python3 tools/py/bbtools/rleaccel_auto.py {m} --replay '{schedule}' --macro {macro}"),
    "blockjump": ("<code>tools/py/blockjump/run.py</code>",
                  "python3 tools/py/blockjump/run.py {m} {tmax} log.txt --wall {seconds}"),
    "Quick_Sim": ("Shawn Ligocki's <code>Quick_Sim.py</code> (github.com/sligocki/busy-beaver, commit cc35611)",
                  "python3 Code/Quick_Sim.py -r --max-loops={macro} {m}"),
    "counter_map": ("<code>tools/outside/counters/run.py</code>", "python3 tools/outside/counters/run.py run {seconds} {m}"),
    "dm_map": ("<code>tools/outside/run_maps.py</code>", "python3 tools/outside/run_maps.py {seconds} {m}"),
}
DM_TEXT = ("DeepMind's reduction of this machine (google-deepmind/cryptids, Lean; our plain copy is "
           "<code>outside/dm_map.lean</code>), compiled and run by {tool} from its start, makes {macro:,} macro steps without "
           "a halt, in {seconds:,} seconds. The largest number in its state then has {digits:,} digits. The tape is as wide "
           "as that number up to a factor of 100 (compared in the first 120 states), and the head has visited every "
           "written cell, so that is more than {depth} machine steps. The copy is tested, not proved: its first {matched} "
           "tapes occur, in order, in the direct run. It says nothing about later steps.")
QS_TEXT = ("{tool} with recursive rules (<code>-r</code>: a macro machine with a block size it picks itself and a back "
           "symbol, rules proved symbolically from repeated tape shapes, and rules whose proofs use earlier rules) runs "
           "{macro:,} loops from blank tape without a halt, in {seconds:,} seconds of a 2-minute screen. That is more than "
           "{depth} machine steps. It is an outside program, run here without changes; it reported no rule that "
           "repeats forever, so it does not decide the machine.")
REC_TEXT = ("The run-length simulator {tool} (blocks of {K} cells{back}, runs crossed in one step, cycle jumps used only after "
            "a symbolic proof of the one-cycle rule, and proofs that may themselves apply earlier rules to symbolic "
            "lengths, with exact polynomial step counts; tested cell for cell against direct runs) runs {macro:,} macro "
            "steps from blank tape without a halt, in {seconds:,} seconds. That is more than {depth} machine steps. "
            "It found no rule that repeats forever, so it does not decide the machine.")

BJ_TEXT = ("The block-cycle accelerator {tool} (a hub window and two sides cut into blocks; each block's run under the "
           "periodic stream of visits it receives is computed once, every assumed return state is checked one level "
           "further out, and a jump stops before the first visit not checked; on the sweep of 6 December 2026 every "
           "tape it recorded up to 2&middot;10<sup>10</sup> steps, 9,209 tapes of 465 machines, equals plain C "
           "simulation cell for cell) makes {jumps:,} jumps from blank tape without a halt, in {seconds:,} seconds. "
           "That is more than {depth} machine steps. It proves nothing about the run after that, so it does not decide "
           "the machine.")

REC_TOOL = "<code>tools/py/bbtools/rleaccel_rec.py</code>"
REPROBE_TEXT = ("The run-length simulator {tool} (runs crossed in one step, cycle jumps used only after a symbolic proof "
                "of the one-cycle rule, proofs that may apply earlier rules, exact polynomial step counts), driven by "
                "{tool2}: when the run stalls, the tape is converted to other block sizes, with and without a back "
                "symbol, the conversions race briefly, and the furthest goes on. Each conversion is checked cell for cell "
                "against the tape it replaces, and leaves the step count unchanged. Schedule: {sched}. It runs {macro:,} "
                "macro steps from blank tape without a halt, in {seconds:,} seconds. That is more than {depth} machine "
                "steps. It found no rule that repeats forever, so it does not decide the machine.")

AUTO_TEXT = ("The run-length simulator {tool} (runs crossed in one step, cycle jumps used only after a symbolic proof of "
             "the one-cycle rule, proofs that may apply earlier rules, one-cycle Collatz rules "
             "for residue classes, exact step counts), driven by the best-mode driver {tool2}: every setting (block size, back window, motif tape, rule options) starts from "
             "blank tape and the better half goes on each round; when the winner stalls, its tape is converted to every "
             "other setting and they race again. Each conversion is checked cell for cell against the tape it replaces, "
             "and leaves the step count unchanged. Schedule: {sched}. It runs {macro:,} macro steps from blank tape "
             "without a halt, in {seconds:,} seconds. That is more than {depth} machine steps. It found no rule that "
             "repeats forever, so it does not decide the machine.")
CM_TEXT = ("The map in DeepMind's proof for this machine (google-deepmind/cryptids, Lean), written out by hand from the "
           "rules inside the proof (<code>tools/outside/counters/{map}</code>) and run by {tool}, makes {macro:,} macro steps "
           "without a halt, in {seconds:,} seconds. That is more than {depth} machine "
           "steps, counted only from {why}. The program is tested, not proved: every one of its rules, from hundreds or thousands of random states, equals a direct "
           "run cell for cell. It says nothing about later steps.")
CM_WHY = {"odometer.py": "the most visits that one round pays to one place of the odometer",
          "needle5.py": "the largest number that one round adds to a binary counter on the tape, one at a time",
          "needle3.py": "the largest number that one round adds to a binary counter on the tape, one at a time"}
OPT_WORDS = {"a": "all affine rules", "o": "no affine rules", "s": "no residue splits", "c": "no Collatz rules",
            "g": "order splits (a run that drains by a varying amount, e.g. while another doubles)",
            "j": "drain jumps (many cycles of an order-split rule at once)"}


def setting_words(lab):
    """'6b2:s' -> 'blocks of 6 with 2 blocks carried behind, no residue splits'"""
    lab, _, opts = lab.partition(":")
    g = re.match(r"^(\d+)(?:b(\d*))?(?:m(\d*))?$", lab)
    k, w, mw = g.group(1), g.group(2), g.group(3)
    t = "blocks of %s" % k
    if w is not None:
        t += " with a back symbol" if w in ("", "1") else " with %s blocks carried behind" % w
    if mw is not None:
        t += " with motif words" + ("" if mw == "" else " up to %s cells" % mw)
    return ", ".join([t] + [OPT_WORDS[o] for o in opts])


def sched_words(schedule):
    out = []
    for part in schedule.split(","):
        lab, at = part.split("@")
        what = setting_words(lab)
        out.append(what + (" from the start" if at == "0" else " from macro step {:,}".format(int(at))))
    return out


def sci_html(log10):
    """10^log10 as 'a.bc&middot;10<sup>n</sup>' (rounded down, so the claim stays true)"""
    n = math.floor(log10)
    a = math.floor(10 ** (log10 - n) * 100) / 100
    if a >= 10:
        a, n = 1.0, n + 1
    sup = f"{n:,}"
    return f"{a:.2f}&middot;10<sup>{sup}</sup>" if a != 1 else f"10<sup>{sup}</sup>"


def sci_text(log10):
    n = math.floor(log10)
    a = math.floor(10 ** (log10 - n) * 100) / 100
    return f"{a:.2f}e{n}"


def back_width(r):
    """"back": false/true (one block carried behind the head) or a number of blocks"""
    return int(r.get("back") or 0)


def back_arg(r):
    w = back_width(r)
    return "" if w == 0 else "b" if w == 1 else "b%d" % w


def back_text(r):
    w = back_width(r)
    if w == 0:
        return ""
    if w == 1:
        return " with a back symbol: the head carries the block behind it, as in Quick_Sim"
    n = {2: "two", 3: "three"}.get(w, str(w))
    return " with a %s-block back window: the head carries the %s blocks behind it, so a turn that reaches that far back is one macro step" % (n, n)


def back_what(r, sep):
    w = back_width(r)
    return "" if w == 0 else sep + "a back symbol" if w == 1 else sep + "%d blocks carried behind" % w


def claim_for(r):
    m, K, macro = r["machine"], r.get("K"), r.get("macro")
    tool, cmd = TOOLS[r["tool"]]
    depth = sci_html(r["log10"])
    if r["tool"] == "Quick_Sim":
        text = QS_TEXT.format(tool=tool, macro=macro, seconds=r["seconds"], depth=depth)
    elif r["tool"] == "rleaccel_rec.py":
        text = REC_TEXT.format(tool=tool, K=K, macro=macro, seconds=r["seconds"], depth=depth,
                               back=back_text(r))
        if r.get("collatz"):
            text = text.replace("with exact polynomial step counts;", "with exact polynomial step counts, and "
                                "one-cycle Collatz rules (a cycle proved for every length in a residue class, such as "
                                "x = 2w + 1 going to 3w + 4, taken one cycle at a time);")
    elif r["tool"] == "rleaccel_auto.py":
        text = AUTO_TEXT.format(tool=REC_TOOL, tool2=tool, macro=macro, seconds=r["seconds"], depth=depth,
                                sched="; ".join(sched_words(r["schedule"])))
    elif r["tool"] == "counter_map":
        text = CM_TEXT.format(tool=tool, macro=macro, seconds=r["seconds"], depth=depth, map=r["map"], why=CM_WHY[r["map"]])
    elif r["tool"] == "dm_map":
        text = DM_TEXT.format(tool=tool, macro=macro, seconds=r["seconds"], digits=r["digits"], depth=depth,
                              matched=r["matched"])
    elif r["tool"] == "blockjump":
        text = BJ_TEXT.format(tool=tool, jumps=r["jumps"], seconds=r["seconds"], depth=depth)
    elif r["tool"] == "rleaccel_reprobe.py":
        text = REPROBE_TEXT.format(tool=REC_TOOL, tool2=tool, macro=macro, seconds=r["seconds"], depth=depth,
                                   sched=", ".join(sched_words(r["schedule"])))
    else:
        back = (", with a back symbol: the head carries the block behind it, as in Quick_Sim," if r.get("back") else ",")
        text = (f"The run-length simulator {tool} (blocks of {K} cells{back} runs of a block crossed in one step, and cycle "
            f"jumps, each used only after its one-cycle rule has been proved symbolically for all lengths above the "
            f"minimums it needs; tested cell for cell against direct runs) runs {macro:,} macro steps from blank tape "
            f"without a halt, in {r['seconds']:,} seconds. That is more than {depth} machine steps. "
            f"It found no rule that repeats forever, so it does not decide the machine.")
    what = ("Quick_Sim" if r["tool"] == "Quick_Sim" else "blockjump" if r["tool"] == "blockjump"
            else "DeepMind's reduction" if r["tool"] in ("dm_map", "counter_map") else "block size re-probed" if r["tool"] == "rleaccel_reprobe.py"
            else "best mode" if r["tool"] == "rleaccel_auto.py" else f"blocks of {K}" + back_what(r, " and "))
    if r.get("collatz"):
        what += ", Collatz rules"
    return {"level": "trusted", "title": f"No halt in the first {depth} steps ({TAG}, {what})", "text": text,
            "where": "<code>" + cmd.format(m=m, K=K, macro=macro, b=back_arg(r), schedule=r.get("schedule", ""),
                                         tmax=r.get("tmax", ""), seconds=r["seconds"]) + "</code>"}


def apply(spec, r):
    claims = [c for c in spec["claims"] if f"({TAG}" not in c.get("title", "")]
    new = claim_for(r)
    # after the last trusted "No halt in ..." claim, else before the first heuristic/open one
    at = None
    for i, c in enumerate(claims):
        if c.get("title", "").startswith("No halt in") and c.get("level") in ("kernel", "native", "trusted"):
            at = i + 1
    if at is None:
        at = next((i for i, c in enumerate(claims) if c.get("level") in ("heuristic", "open")), len(claims))
    claims.insert(at, new)
    spec["claims"] = claims
    ex = spec.get("explainer")
    if isinstance(ex, dict) and isinstance(ex.get("facts"), list):
        facts = [f for f in ex["facts"] if not f.get("text", "").startswith(("No halt in the run-length accelerator", "No halt in an accelerated run"))]
        facts.insert(0, {"level": "trusted", "value": sci_html(r["log10"]) + " steps",
                         "text": ("No halt in an accelerated run (Quick_Sim, an outside program)." if r["tool"] == "Quick_Sim"
                                  else "No halt in the block-cycle accelerator (blockjump: checked block returns, jumps over whole visit cycles)."
                                  if r["tool"] == "blockjump"
                                  else "No halt in an accelerated run (DeepMind's reduction, run as a program)."
                                  if r["tool"] in ("dm_map", "counter_map")
                                  else "No halt in the run-length accelerator (proved cycle jumps, block size re-probed when the run stalls)."
                                  if r["tool"] == "rleaccel_reprobe.py"
                                  else "No halt in the run-length accelerator (proved cycle jumps, best-mode driver: "
                                  "every block size, back window, motif tape and rule option tried, switched when the run stalls)."
                                  if r["tool"] == "rleaccel_auto.py"
                                  else f"No halt in the run-length accelerator (proved cycle jumps, blocks of {r['K']}"
                                  + back_what(r, ", ") + ").")})
        ex["facts"] = facts
    s = SUMMARY_RE.sub("", spec.get("summary", "")).rstrip()
    spec["summary"] = (s + " " if s else "") + f"Accelerated run: no halt in {sci_text(r['log10'])} steps."
    spec["generated"] = False
    return spec


def main(check=False, only=None):
    with open(os.path.join(HERE, "accel_runs.json")) as f:
        runs = json.load(f)["runs"]
    stale = []
    for r in runs:
        if only and r["machine"] not in only:
            continue
        p = os.path.join(HERE, r["machine"], "status.json")
        with open(p) as f:
            old = f.read()
        spec = apply(json.loads(old), r)
        new = json.dumps(spec, indent=1, ensure_ascii=False) + "\n"
        if new != old:
            stale.append(r["machine"])
            if not check:
                with open(p, "w") as f:
                    f.write(new)
    if check and stale:
        print("not current:", *stale)
        return 1
    print(len(runs), "runs,", len(stale), "files", "stale" if check else "written")
    return 0


if __name__ == "__main__":
    sys.exit(main("--check" in sys.argv, [a for a in sys.argv[1:] if not a.startswith("--")]))
