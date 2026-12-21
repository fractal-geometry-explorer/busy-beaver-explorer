# Adds the 3-4 December 2026 sections and claims to the READMEs and status.json of the wiki-family machines.
# python3 docs_update.py /home/user/bbe/holdouts   (idempotent: skips a machine whose README already has the marker)
import json, sys, os
H = sys.argv[1]
P = "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF"
SL = "holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp"
MK = "<!-- wiki-family 2026-12-03 -->"
TW = "1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF"

ORBITS = f"""Every machine of the two Wiki clusters (the Pascal table `{P}` and its slow twin table `{TW}`, each
started in several states) follows the Pascal machine's list program `astep` (`lean/End.lean` there) from one of
six starts. `{SL}` is that machine's bit-parallel `c/bitlist.cpp` with the start as a parameter; it
matches the byte version state for state for 20,000 list steps from each start (`verify`), and `tmfind`/`tmcheck` run
the plain table from blank tape and check that the configuration of every list state occurs in the run, in order:

| table, start state | holdout | first right turn (step) | list start `EO W none p` | list states matched (machine steps) |
|---|---|---:|---|---:|
| Pascal, A | `{P}` | 12 | `b a`, 1 | 44,873 (10^9) |
| Pascal, C (mirror) | `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | 26 | `b a b a`, 1 | 44,920 (10^9) |
| Pascal, D (mirror) | `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | 46 | `b a b a a a`, 0 | 42,477 (10^9) |
| Pascal, E | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | 48 | `b a b a a a`, 1 | 45,969 (10^9) |
| Pascal, F | `1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD` (halts) | 11 | `b a`, 0 | the list program fails after 5,127 states ("even bounce blocked by far part", step 17,619,323); the machine halts at 17,825,053 |
| twin, A | `{TW}` | 14 | `b a`, 1 (= Pascal A) | 33,878 (10^9) |
| twin, B | `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | 29 | `b a b a`, 1 (= Pascal C) | 33,839 (10^9) |
| twin, C (mirror) | `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | 28 | `b a b a`, 0 (its own) | 37,666 (10^9) |
| twin, E | `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | 60 | `b a b a a a`, 1 (= Pascal E) | 32,425 (10^9) |
| twin, F | `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | 11 | `b a`, 0 (= Pascal F) until list state 5,127; then a new start | 5,127, then from step 26,845,278 another 28,672 (10^9) |

(The twin table's run is compared in its state E, which `Twin.lean`'s `Sim` pairs with the Pascal machine's E on an
identical tape.) So the Wiki's "same behaviour from every start state" (and DeepMind's "E1 sibling" labels) is
literally true at the level of the list program, but it is **not an equivalence**: the six list orbits are different.
`hashes` over the first 3·10^5 list states of the six starts (`A`, `C`, `D`, `E`, `baba:0`, the twin-F restart) finds
no state in common between any two. Each machine is its own run of the same list program, and one non-halting
argument covers the cluster only if it is an invariant closed under `astep` that contains all six starts.
(`Twin.lean`'s `sim_step` is about the tables, not the start, so each twin-table machine follows its Pascal partner
up to the first *break*; only for start A is it proved, `NoBreak.lean`, that the list hypothesis rules out breaks.)"""

TWF = """**The twin of a halting machine (observed, `tmfind`).** Started in F, the Pascal table is
`1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD`, which halts after 17,825,053 steps; its list program (start `EO [b, a] none 0`)
fails after 5,127 list states. This machine is the slow twin started in F, so it follows that run step for step
(1.5 times slower) up to the twin's halt, which is a *break* here: `Twin.lean`'s `break_one`, the twin halts on
`B> 1` and this machine writes 0 and goes on. The last matched list state is at step 26,440,057. At step 26,845,278
the tape is again a right turn of list shape, `EO W none 0` with `W` 3,979 letters long (`c/restart_eo.txt`, nearest
letter first), and from there every one of the next 28,672 list states occurs in the run, in order, up to step
10^9. So this holdout is (observed) the Pascal list program from that start.
`START=@c/restart_eo.txt ./startlist lr` ran it 5,351,133 list steps without a failure of `astep` (zone up to
3,359,151 letters; E reads the last 1 at list steps 0, 4,007, 4,012 (during a crossing, the only blank-end crossing
turn without a witness, list step 4,012), 10,900, 23,130, 44,518, 82,164, ..., 2,543,250, 4,466,525, a factor of
about 1.75 apart; 3,053 crossing turns with blank end in all, all early). Not proved: that the restart is exact
(no Lean), and that no later break of the twin relation occurs."""

def runs_cell(txt):
    return txt

def add(m, section, claims, verdict=None, summary=None):
    d = os.path.join(H, m)
    rp = os.path.join(d, "README.md"); r = open(rp).read()
    if MK in r: print("skip", m); return
    i = r.find("\n## Pages")
    sec = "\n" + MK + "\n" + section.strip() + "\n"
    r = r[:i] + "\n" + sec + r[i:] if i >= 0 else r + sec
    open(rp, "w").write(r)
    sp = os.path.join(d, "status.json"); s = json.load(open(sp))
    s["claims"].extend(claims)
    s["asof"] = "Status as of 4 December 2026."
    if verdict: s["verdict"] = [verdict]
    if summary: s["summary"] = summary
    json.dump(s, open(sp, "w"), indent=1, ensure_ascii=False); open(sp, "a").write("\n")
    print("updated", m)


JOB = "`/mnt/project-files/jobs/{}-pascal-list-1e8` (registered with `longrun.py`, 10^8 list steps, not run yet{})"
def lc(level, title, text, where): return {"level": level, "title": title, "text": text, "where": where}
ORB_CLAIM = lambda start, n: lc("trusted", "The list program reproduces the run (3 December 2026)",
    f"Started from this machine's first right turn ({start}), the Pascal machine's list program <code>astep</code> gives configurations that all occur, in order, in the plain run from blank tape: {n} list states in 10<sup>9</sup> steps.",
    "<code>tmcheck</code>/<code>tmfind</code> of <code>" + SL + "</code>")
DIST = lc("trusted", "The Wiki's start-state cluster is not an equivalence",
    "The machines of the Pascal table and of its slow twin table, started in any state, all follow the same list program, but from six different starts; no two of these list orbits share a state in their first 3&middot;10<sup>5</sup> list steps. So settling one of these holdouts does not settle another, unless the argument is an invariant of the list program containing all six starts.",
    "<code>hashes</code> mode of <code>" + SL + "</code>")

def main():
    cl1 = {
      "1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---": ("C", "<code>EO [b, a, b, a] none 1</code>, step 26", "44,920", None),
      "1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB": ("D", "<code>EO [b, a, b, a, a, a] none 0</code>, step 46", "42,477",
          "6,570,181 list steps (20 minutes on one core, previous bound 10<sup>6</sup>) without a failure of <code>astep</code>: 3,417,606 <code>T</code>, 3,152,542 <code>T2</code>, 33 <code>EO</code> turns, zone up to 3,735,694 letters (about 7.5&middot;10<sup>6</sup> cells, of the order of 10<sup>13</sup> machine steps by the README's growth estimate). E reads the last 1 during a crossing once more after 10<sup>6</sup> (list step 1,310,253, near part of 9 letters, the <code>b a b a^6</code> window of <code>window_W3</code>), and the only crossing turn without a witness after 10<sup>6</sup> is the one right after it. 458,003 crossing turns with blank end, 6 without a witness, all in such windows."),
      "1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF": ("E", "<code>EO [b, a, b, a, a, a] none 1</code>, step 48", "45,969", None),
    }
    for m,(X,start,n,run) in cl1.items():
        sec = "## The six list orbits of the Wiki clusters (3 December 2026)\n\n" + ORBITS + "\n\n"
        if run: sec += "**Further along (`START=" + X + " ./startlist lr`, trusted).** From this start: " + run.replace("<code>","`").replace("</code>","`").replace("<sup>","^").replace("</sup>","").replace("&middot;","·") + "\n\n"
        sec += "**Long run.** " + JOB.format(m, ", seeded with the 6,570,181-step state" if run else "") + "; `START=" + X + " ./startlist lr K` follows the checkpoint contract of `notes/long-runs.md`.\n"
        claims = [ORB_CLAIM(start, n), DIST]
        if run: claims.append(lc("trusted", "6.57&middot;10<sup>6</sup> list steps without a failure", run, "<code>START=" + X + " ./startlist lr</code> (<code>" + SL + "</code>)"))
        add(m, sec, claims)
    tw = {
      "1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF": ("A", "Pascal A", "33,878"),
      "1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD": ("B", "Pascal C (that is 1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---'s list orbit)", "33,839"),
      "1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA": ("E", "Pascal E (that is 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF's list orbit)", "32,425"),
    }
    for m,(X,who,n) in tw.items():
        sec = "## The six list orbits of the Wiki clusters (3 December 2026)\n\n" + ORBITS + "\n\nThis machine is the twin table started in " + X + "; its right turns are the list states of the " + who + " orbit (observed). If that list program never fails, the Pascal partner never halts; this machine could still halt at a break, which is ruled out in Lean only for start A (`NoBreak.lean`).\n"
        claims = [ORB_CLAIM("twin table from " + X + ": list orbit of " + who, n), DIST]
        add(m, sec, claims)
    m = "1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE"
    sec = "## The six list orbits of the Wiki clusters (3 December 2026)\n\n" + ORBITS + "\n\n" + TWF + "\n\n**Long run.** " + JOB.format(m, ", seeded with the 5,351,133-step state") + ".\n"
    run = "Started in F, the Pascal table halts after 17,825,053 steps. This machine is its slow twin; it survives the twin's halt (a break: the twin halts on <code>B&gt; 1</code>, this machine writes 0 and goes on) and at step 26,845,278 stands at a right turn of list shape with a 3,979-letter zone. From there all of the next 28,672 list states of the Pascal machine's list program occur in its run, in order, up to step 10<sup>9</sup>; the list program ran 5,351,133 list steps from there without a failure (zone up to 3,359,151 letters, one crossing turn with blank end and no witness, at list step 4,012)."
    claims = [lc("trusted", "A Pascal list orbit after the twin's halt (3 December 2026)", run, "<code>tmfind</code> (with REFIND=1) and <code>lr</code> of <code>" + SL + "</code>; start in <code>c/restart_eo.txt</code>"), DIST]
    add(m, sec, claims, verdict="<b>The question is open.</b> This is the slow twin of the Pascal table 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF started in F, a run that halts after 17,825,053 steps. This machine survives that halt (it is a break of the twin relation, not a halt here) and afterwards, from step 26,845,278, follows the Pascal machine's list program from a new start (observed for 28,672 list states up to 10<sup>9</sup> steps). That list program ran 5.35&middot;10<sup>6</sup> list steps from there without a failure.")

main()

