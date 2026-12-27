#!/usr/bin/env python3
"""Rank the undecided holdouts by how close each one is to being decided, and say what the next concrete step is.

Reads what the repository already records about each machine (the index rows of build_pages.py, every status.json,
families.json, the Collatz triage of tools/collatz/triage.json and the number-theory ranking of
tools/number-theory/ranking.json), puts each undecided machine on one rung of a ladder of "what is left", adjusts the
score for the work already proved, and writes

  holdouts/ranking.json            the ranking (one record per undecided machine) and the top attacks
  holdouts/RANKING.md              the top attacks and the method, for reading on GitHub
  pages/holdouts/ranking.html      the sortable page

The score is a judgement computed from recorded facts, not a probability and not a result. Run:
  python3 holdouts/rank.py
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import build_pages  # noqa: E402
import build_overview  # noqa: E402

ASOF = "25 December 2026"

# The ladder: what is left before the machine is decided. Base scores are on a 0-100 scale.
STAGES = {
    "outside": (92, "Outside proof to compile", "A complete outside proof exists; only checking it is left."),
    "reported": (80, "Halt reported elsewhere", "Another group reports the halting step; a checked proof of it is left."),
    "gap": (62, "One named gap", "A Lean reduction covers every case but one or two named ones."),
    "finite": (46, "Finite or inequality question", "The macro model is proved; what is left is one invariant or inequality with no number theory in sight."),
    "hunt": (36, "Halt hunt", "An exact macro simulator exists and halting looks plausible; a long run could find the halt."),
    "model": (25, "Model partly proved", "Part of the macro structure is proved; the rule that decides halting is not."),
    "number": (14, "Collatz-type question", "Halting is reduced to an orbit of an explicit map that behaves like a Collatz problem."),
    "decode": (10, "Not decoded yet", "The behaviour is described but its rules are not decoded."),
    "cryptid": (5, "Cryptid", "A community cryptid: an open number-theory problem."),
}
ORDER = list(STAGES)

ROUTE = {"halt": "halting", "nonhalt": "non-halting", "either": "either"}
WORK = {"compute": "compute", "lean": "Lean proof", "search": "solver search", "research": "new idea",
        "decode": "decoding"}

# Families (families.json ids) -> (stage, route, work) by default.
FAMILY_DEFAULT = {
    "R00": ("outside", "halt", "compute"),
    "R01": ("number", "nonhalt", "research"),
    "R02": ("finite", "nonhalt", "search"),
    "R03": ("model", "either", "lean"),
    "R04": ("hunt", "halt", "compute"),
    "R05": ("model", "nonhalt", "lean"),
    "R06": ("hunt", "halt", "compute"),
    "R07": ("finite", "either", "lean"),
    "R08": ("model", "either", "lean"),
    "R09": ("model", "either", "lean"),
    "R10": ("hunt", "halt", "compute"),
    "R11": ("hunt", "halt", "compute"),
    "R12": ("decode", "either", "decode"),
    "R13": ("model", "either", "research"),
    "R14": ("decode", "either", "decode"),
    "R15": ("number", "either", "research"),
}

# Collatz triage bucket (tools/collatz/triage.json) -> stage for R15 machines.
COLLATZ = {"external": "outside", "hunt": "hunt", "prove-map": "model", "number-theory": "number", "decode": "decode"}

PASCAL_GAP = ("Prove the two right-turn cases Lean does not cover yet: an even head block meeting a walled zone, and "
              "the crossing phase (the block-lengths-mod-4 summary that the abstraction in py/absz.py lacks). With "
              "them the observed 2-cell-letter invariant becomes a theorem and the machine never halts.")

R08_NEXT = ('Prove a bound on the speed of the front of the cascade (measured: about 3.3 cells per doubling of the time); that would turn the window bounds into astronomically large no-halt bounds, but a decision needs a new idea about what the old zone does once the disturbance from the new zone reaches it.')

# Machine-specific judgements, read from each machine's README and the latest pull requests (up to #348; the
# one-lemma board, refreshed 24 December 2026 at #1018, overrides their next-step text where it has an entry).
OVERRIDES = {
    # Vampire family orbit O2 (its triage record predates the outside report).
    "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---": dict(
        stage="reported", route="halt", work="compute",
        why="Vampire family, orbit O2: Thomas Reus's repository reports a halt at Bell 731,899,010,932 (two computers); Lean proves the halts-iff for orbits inside the 99-context table.",
        next="Run bb6-vampire-family/c/orbit.c to the reported halting pass with context counting, regenerate the table, then evaluate a chunked (2-adic) check in Lean with native_decide on a large machine."),
    # R05, running parity (Pascal's triangle mod 2).
    "1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF": dict(
        stage="gap", route="nonhalt", work="lean",
        why="Lean proves one bounce is one row of Pascal's triangle mod 2 (Lucas), that an odd head block halts, and absorption and walled bounces (PR 348). Every right turn is covered except two cases.",
        next=PASCAL_GAP),
    "1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF": dict(
        stage="gap", route="nonhalt", work="lean",
        why="Same table as 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF, renamed; Pascal.lean and Lucas.lean are ported (py/port_pascal.py).",
        next="Port Absorb.lean as Pascal.lean was ported, then the same two cases: " + PASCAL_GAP[0].lower() + PASCAL_GAP[1:]),
    "1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB": dict(
        stage="finite", route="nonhalt", work="lean",
        why="Mirrored start of the Pascal table: every theorem there is about the table, so it applies after exchanging the tape sides; the 2-cell-letter invariant holds for 10^9 steps.",
        next="Port Pascal.lean, Lucas.lean and Absorb.lean with the tape sides exchanged, then close the same two cases as the Pascal machine."),
    "1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---": dict(
        stage="finite", route="nonhalt", work="lean",
        why="Mirrored start of the Pascal table: every theorem there is about the table, so it applies after exchanging the tape sides; the 2-cell-letter invariant holds for 10^9 steps.",
        next="Port Pascal.lean, Lucas.lean and Absorb.lean with the tape sides exchanged, then close the same two cases as the Pascal machine."),
    "1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF": dict(
        stage="finite", route="nonhalt", work="lean",
        why="Slowed-down twin of the Pascal machine: Lean (Twin.lean) proves it follows that machine step for step up to a break and neither halts if no break comes.",
        next="Once the Pascal machine is proved non-halting, prove that no break comes (the twin's halt F> 0 0 1 1 is not the Pascal machine's)."),
    "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB": dict(
        stage="finite", route="nonhalt", work="lean",
        why="Rule 102 machine: Lean proves the round trip is rule 102 for every length, its Lucas closed form, and that the danger pattern y 10 y^n 0 halts (PR 348).",
        next="Show the run never builds the danger pattern: a gap reaches all y only if it is a row of Pascal's triangle mod 2, so bound which gaps the defect jumps create."),
    # Number-theory tier A: no number theory needed.
    # Wall stack: Lean proves walls of the stack's own form that halt (halting_wall), so no invariant that forgets
    # the counts can work; what is left is a 2-adic coincidence, as for the 3/2-map cryptids (README).
    "1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC": dict(
        stage="number", route="either", work="research",
        why="Wall stack: the stack rules are proved in Lean (PR 344), and so are halting walls of the stack's own form (halting_wall), so a closed set of walls that forgets the counts cannot exist; a halt needs a 2-adic coincidence, and the reachable walls get at most 10% of the way there.",
        next="None beyond number theory: show the counts never meet the 2-adic condition of the README, or run the stack map far in case they do."),
    # F02 pair: Lean reduces both to one statement per round (nonhalt_of_need); the ninth pass of the README
    # (28 November 2026) found that statement to be about irregular digits of the conserved value.
    "1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF": dict(
        stage="number", route="nonhalt", work="research",
        why="Binary counter with doublers: Lean proves the machine never halts if from round 9 on each round's defect needs at most one visit (nonhalt_of_need); the defect needs 3 or 4 against 2^(k/2). The defect dies where the conserved value is irregular, and the induction that would make the exact top layers a floor does not close, so what is left is a digit-statistics question.",
        next="Show that no defect crosses the irregular band between the front and the exact layers (a statement about the digits of the value at precision 2^(-3k/2)), or find a potential that tolerates contact with the exact layers; the cut tapes of py/floor.py are the test cases."),
    "1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---": dict(
        stage="number", route="nonhalt", work="research",
        why="Binary counter with doublers, the twin of 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF: Lean proves it has the same rounds and the same reduction (nonhalt_of_need), so it stands or falls with that machine's digit question.",
        next="The same statement as for 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF; one proof settles both."),
    # R08, the four leftmost-zone machines. The zone reduction and the two-zone cascade are proved (halts_iff_zone,
    # Cascade.lean, Window.lean; Shield.lean for 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA), so what is left is the
    # orbit of an explicit, pseudo-random cascade of one-bit cells.
    "1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA": dict(
        stage="number", route="either", work="research",
        why="Leftmost-zone machine: Lean proves the zone reduction (the block of words enters only mod 3), halts iff the zone orbit halts, and that the orbit is a cascade of one-bit cells; windows of the cascade give no halt in 1.5·10^39 steps. The disturbance from the new zone reaches the old zone only after about 10^860 sweeps (extrapolated), and nothing predicts what it does there.",
        next=R08_NEXT),
    "1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA": dict(
        stage="number", route="either", work="research",
        why="One of the four leftmost-zone machines (see 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA): the zone reduction and the two-zone cascade are proved in Lean.",
        next=R08_NEXT),
    "1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA": dict(
        stage="number", route="either", work="research",
        why="One of the four leftmost-zone machines (see 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA): the zone reduction and the two-zone cascade are proved in Lean. Lean also proves the stranded block shields the old zone (Shield.lean).",
        next=R08_NEXT),
    "1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB": dict(
        stage="number", route="either", work="research",
        why="One of the four leftmost-zone machines (see 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA): the zone reduction and the two-zone cascade are proved in Lean.",
        next=R08_NEXT),
}

# The recommended attacks, each a group of machines one piece of work would settle. 'pick' selects members.
ATTACKS = [
    dict(key="vampire", title="Prove the reported vampire-family halts",
         pick=lambda r: r["stage"] == "reported",
         route="halt", work="compute",
         what="Seven machines on four orbits. Lean already proves each halts iff its orbit of an explicit map reaches a "
              "halting context, and Thomas Reus's repository reports the halts at Bell 7.3·10^11 to 2.0·10^12. Left: "
              "list the contexts up to the halt (one long orbit.c run per orbit), and a chunked 2-adic check written "
              "in Lean with a soundness proof, evaluated by native_decide.",
         need="One large-memory machine for the orbit runs (the numbers reach 7·10^11 bits) and the Lean evaluation; "
              "not available (no larger servers, 21 December), so the attack stays parked."),
    dict(key="r02", title="Automaton search on the clock-and-word maps (R02)",
         pick=lambda r: r["fam"] == "R02",
         route="nonhalt", work="search",
         what="The clock lemma is in Lean for every R02 machine on the six shared tables, and the exact accelerated simulator runs them all (no halt past 10^162 steps). Left is one finite-state question per machine: a regular "
              "language of words that the word map P keeps and that never triggers the halting rebuild. A SAT search on "
              "the word alone is far smaller than the whole-tape search that failed. On 25 December two lemmas of this kind "
              "for the four machines on the table of 1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF turned out false (a word "
              "of 47 cells makes one trip halt), so a language has to exclude such words; an exact two-list machine and "
              "runs past 10^278 steps are there for a new search.",
         need="Solver time (many CPU-hours of SAT, easy to parallelise)."),
    dict(key="wallstack", title="Wall stack: rule out the 2-adic coincidence",
         pick=lambda r: r["m"] == "1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC",
         route="either", work="research",
         what="The stack rules are in Lean, and so are halting walls of the stack's own form (halting_wall), so no "
              "invariant that forgets the counts can work. A halt needs a count to fail a 2-adic condition and then two "
              "exact values, as for the 3/2-map cryptids.",
         need=""),
    dict(key="countdown", title="Halt hunts on the countdown counters (R04, R11)",
         pick=lambda r: r["fam"] in ("R04", "R11"),
         route="halt", work="compute",
         what="Base-4 and ternary odometers with countdown timers. Short-timer tapes of this shape are proved to halt, "
              "and this kind of family gave half the decisions of the week of 13 November. Exact odometer jumps (the "
              "PR 83 / 89 method) to the first top-level overflow; the collapse pair has an exact cycle law already. "
              "Since 14 December the exact event engines took the base-4 wall counters past their next top digit "
              "(10^5723 and 10^996 steps), the nested ternary counter past its second-digit collapse (7.2·10^1584; a "
              "drain law forecasts every collapse ahead), and the collapse pair's twin past its far-end collapse "
              "(2.1·10^350), all without a halt; the timer twins' list map is a residue question (Lean overflow law "
              "for runs 2 to 14).",
         need="Long CPU runs, one machine each."),
    dict(key="r08", title="Front speed of the cascade for the four R08 machines",
         pick=lambda r: r["m"] in ("1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA", "1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA",
                                   "1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA", "1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB"),
         route="either", work="research",
         what="The leftmost-zone reduction and the two-zone cascade are proved in Lean; halting is one explicit cascade "
              "of one-bit cells. A bound on the speed of the front (measured: 3.3 cells per doubling) would give huge "
              "no-halt bounds; deciding needs a new idea about the old zone once the front reaches it.",
         need=""),
    dict(key="r07", title="Rebuild maps and the wall invariant (R07)",
         pick=lambda r: r["fam"] == "R07",
         route="either", work="lean",
         what="Up/down counters and two binary counters with rebuilds. Since 14 December the closed rebuild map is a "
              "Lean theorem (rebuild_complete) for the three up/down counters 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB, "
              "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC--- and 1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE, for every walk that stops below the top pair; left is an invariant that keeps the walk "
              "there, which is a coin-flip lottery (parked on 23 December as r07wall), and for the others the PR 57/58 wall invariant extended to rebuilds that read only part of the "
              "counter. What remains after that is a number-theoretic inequality.",
         need=""),
]


# One-lemma board tiers (one_lemma_away.json), most useful first.
TIER_ORDER = ["lemma", "pair", "nearly", "orbit"]
TIER_BONUS = {"lemma": 4, "pair": 2, "nearly": 1, "orbit": 0}
# Lemma-odds class of a board entry (LEMMA_ODDS.md): S structural, H hazard, V vanishing hazard, M mixed, F false/moved.
CLASS_BONUS = {"S": 3, "M": 1, "H": 0, "V": -1, "F": -2}

# halting_odds of status.json (tools/halting-odds/README.md): route and target -> score adjustment.
ODDS_ROUTE_ADJ = {"verify": 15, "hunt": 4, "neither": -6, "proof": 0, "model": 0, "decode": 0}
# Targets where a structural proof is plausible gain; exact coincidences, drifting walks and coin-type halts lose.
ODDS_TARGET_ADJ = {"regular": 3, "blocked": 3, "receding": 2, "power": 2, "word": 0, "unknown": 0,
                   "exact": -3, "walk": -3, "coin": -6}


def closer(a, b):
    """The rung closer to a decision."""
    return a if ORDER.index(a) <= ORDER.index(b) else b


def short(t, n=300):
    t = re.sub(r"\s+", " ", strip(t or ""))
    return t if len(t) <= n else t[:n - 4].rsplit(" ", 1)[0] + " ..."


def board_by_machine():
    """Each machine's best entry on the one-lemma board (one_lemma_away.json)."""
    b = load("holdouts/one_lemma_away.json")
    parked = {t for it in load("holdouts/parked.json")["items"] for t in it.get("board", [])}
    best = {}
    for e in b["entries"]:
        if e["title"] in parked:
            continue
        for m in e["machines"]:
            if m not in best or TIER_ORDER.index(e["tier"]) < TIER_ORDER.index(best[m]["tier"]):
                best[m] = e
    return best, b.get("asof", "")


def board_next(e):
    t = e["title"].rstrip(".")
    if e["tier"] == "lemma":
        return f"Prove the board's lemma \u201c{t}\u201d: {short(e.get('condition'), 360)}"
    if e["tier"] == "pair":
        return f"Prove the pairing condition \u201c{t}\u201d, which makes two open questions one"
    if e["tier"] == "nearly":
        return f"Write the missing piece \u201c{t}\u201d as a precise statement and prove the reduction to it"
    return (f"Orbit question \u201c{t}\u201d: only a halt found by computation or a new number-theoretic idea "
            "settles it (one-lemma board, orbit tier)")


def parked_by_machine(rows):
    """Map machine -> parked item (parked.json) for every row it covers."""
    p = load("holdouts/parked.json")
    out = {}
    # Most specific first: named machines, then table sets, then whole families.
    tests = [lambda r, it: r["m"] in it.get("machines", []),
             lambda r, it: bool(r["set"]) and r["set"] in it.get("sets", []),
             lambda r, it: r["fam"] in it.get("families", [])]
    for test in tests:
        for it in p["items"]:
            for r in rows:
                if r["m"] in out or not test(r, it):
                    continue
                if it.get("except") == "hunt-on-proved-map" and r["stage"] == "hunt" and r["map"] == "iff":
                    continue
                out[r["m"]] = it
    return out, p


GENERIC_NEXT = {
    "decode": "Decode the macro rules: find the configurations that recur at the tape ends (tools/py word view and "
              "invariant finder), write them as shift rules for the symbolic prover to check in Lean, and locate where "
              "the halting configuration could come from",
    "model": "Find the rule that decides halting inside the proved macro model, prove it in Lean, and run the model "
             "exactly (accelerated) to test it",
    "number": "None beyond number theory; run the proved map far with big integers in case it halts",
    "cryptid": "None beyond number theory; run the proved map far with big integers in case it halts",
}


def load(path):
    with open(os.path.join(REPO, path)) as f:
        return json.load(f)


def strip(s):
    s = re.sub(r"<sup>([^<]*)</sup>", r"^\1", s or "")
    s = re.sub(r"<[^>]+>", "", s)
    return s.replace("&middot;", "·").replace("&times;", "×").replace("&amp;", "&").strip()


NEXT_HEAD = re.compile(r"^## (Next steps|Open, and next steps|Open, next steps|Open: what remains)\s*$", re.M | re.I)


def readme_next(folder):
    """The first item of the README's next-steps section, as plain text (None if there is none)."""
    p = os.path.join(REPO, folder, "README.md")
    if not os.path.exists(p):
        return None
    with open(p) as f:
        md = f.read()
    m = NEXT_HEAD.search(md)
    if not m:
        return None
    body = md[m.end():].split("\n## ")[0].strip()
    items = re.split(r"\n(?=\s*(?:[-*]|\d+\.)\s)|\n\s*\n", body)
    for it in items:
        t = re.sub(r"^\s*(?:[-*]|\d+\.)\s+", "", it.strip())
        t = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", t)
        t = re.sub(r"\s+", " ", t.replace("`", "").replace("**", "")).strip()
        if len(t) > 20 and not t.startswith("|"):
            if len(t) > 420:
                t = t[:417].rsplit(" ", 1)[0] + " ..."
            return t
    return None


def index_rows():
    triage = load("holdouts/triage.json")
    known = {k: v for k, v in load("holdouts/known.json").items() if not k.startswith("_")}
    spec_by = {s["machine"]: s for _, s in build_pages.specs()}
    return build_pages.index_rows(triage, known, spec_by), spec_by


def spec_for(r, spec_by):
    s = spec_by.get(r["m"])
    if s:
        return s
    p = os.path.join(REPO, r["f"], "status.json")
    if os.path.exists(p):
        with open(p) as f:
            return json.load(f)
    return {}


def rank():
    rows, spec_by = index_rows()
    fams = load("holdouts/families.json")
    fam_by_id = {f["id"]: f for f in fams["families"]}
    set_of = {}
    for f in fams["families"] + fams["residual"]:
        for m in f["machines"]:
            set_of[m["m"]] = m.get("set", "")
    collatz = {x["m"]: x for x in load("tools/collatz/triage.json")}
    numth = {x["m"]: x for x in load("tools/number-theory/ranking.json")}

    board, board_asof = board_by_machine()
    undecided = [r for r in rows if r["st"] in ("open", "cryptid", "pr")]
    und_set = {}
    for r in undecided:
        und_set.setdefault(set_of.get(r["m"], ""), []).append(r["m"])

    out = []
    for r in undecided:
        M = r["m"]
        s = spec_for(r, spec_by)
        claims = s.get("claims", [])
        kern = sum(1 for c in claims if c.get("level") == "kernel")
        fam = r["fm"] or ""
        fam_info = fam_by_id.get(fam, {})
        stage, route, work = FAMILY_DEFAULT.get(fam, ("decode", "either", "decode"))
        why, nxt = "", ""
        summary = strip(r["sum"] or r["k"])
        ct = collatz.get(M)
        nt = numth.get(M)

        if fam not in FAMILY_DEFAULT:  # residual F01-F11
            low = summary.lower()
            if re.search(r"halts iff|halts if and only if", low) and r["mt"]:
                stage, route, work = "number", "either", "research"
            elif kern >= 6 or r["mt"]:
                stage, route, work = "model", "either", "lean"
            else:
                stage, route, work = "decode", "either", "decode"
        if fam == "R05":
            stage = "model"
        if ct:
            stage = COLLATZ.get(ct.get("bucket"), stage)
            if ct.get("bucket") == "hunt" and "reports a halt" in (ct.get("odds") or ""):
                stage, route, work = "reported", "halt", "compute"
                why = "Vampire family: " + strip(ct.get("odds"))
            elif ct.get("bucket") == "hunt" and ct.get("outlook") == "probviously-nonhalting":
                stage = "number"
            elif ct.get("bucket") == "hunt":
                route, work = "halt", "compute"
            elif ct.get("bucket") == "prove-map":
                work = "lean"
                if ct.get("outlook") == "probviously-nonhalting":
                    stage = "number"
            elif ct.get("bucket") == "external":
                route = "halt"
            nxt = strip(ct.get("next"))
        if nt and not nxt:
            nxt = strip(nt.get("next"))
            if nt.get("tier") in ("A", "B") and stage == "number":
                stage = "model"
        if r["st"] == "pr":
            stage, route, work = "outside", "halt", "compute"
            nxt = ("Finish the native_compute jobs of busycoq PR 60 for this machine (the framework compiles and "
                   "sample jobs pass; the two machines need about 555 core-hours together), then record the decision.")
        crypt = bool(r["cr"]) or (r["dm"] or {}).get("k") == "cryptid"
        if crypt and stage in ("number", "decode", "model") and r["st"] != "pr":
            stage = "cryptid"

        o = OVERRIDES.get(M)
        if o:
            stage, route, work = o["stage"], o["route"], o["work"]
            why, nxt = o.get("why", why), o.get("next", nxt)

        # The one-lemma board is the freshest record of what is left: its tier moves the rung and its entry
        # replaces older next-step text.
        be = board.get(M)
        bonus = 0
        if be:
            tier = be["tier"]
            if tier == "lemma":
                stage, route, work = closer(stage, "finite"), "nonhalt", "lean"
            elif tier == "nearly":
                stage = closer(stage, "model")
            elif tier == "orbit" and stage in ("gap", "finite", "model", "decode"):
                stage, work = "number", ("compute" if work == "compute" else "research")
            bonus += TIER_BONUS[tier] + CLASS_BONUS.get(str(be.get("odds") or ""), 0)
            why = f"One-lemma board, {tier} tier ({board_asof}): {be['title'].rstrip('.')}. {short(be.get('condition'), 320)}"
            nxt = board_next(be)

        # Halting odds (status.json): a halt hunt that pays moves the machine up, coin-type halts out of reach down.
        od = s.get("halting_odds") or {}
        if od.get("route") == "hunt" and r["mt"] == 1 and stage in ("model", "number", "cryptid", "decode"):
            stage, route, work = "hunt", "halt", "compute"
        if od.get("route") == "verify":
            stage, route, work = closer(stage, "reported"), "halt", "compute"
        bonus += ODDS_ROUTE_ADJ.get(od.get("route"), 0)
        if od.get("route") in ("proof", "model", None):
            bonus += ODDS_TARGET_ADJ.get(od.get("target"), 0)

        if not nxt:
            nxt = readme_next(r["f"]) or ""
        if not nxt and od.get("proof") and od.get("route") in ("proof", "model"):
            nxt = short(od["proof"], 360)
        if not nxt:
            nxt = fam_info.get("short") or GENERIC_NEXT.get(stage, GENERIC_NEXT["decode"])
        nxt = nxt.rstrip(".") + "."
        nxt = nxt[0].upper() + nxt[1:]
        if not why:
            why = summary

        base = STAGES[stage][0]
        progress = max(0, min(kern - 3, 9)) * 0.8  # kernel claims beyond the generated three
        if r["mt"] == 1:
            progress += 3
        elif r["mt"] == 2:
            progress += 1.5
        if r["bl"] and r["bl"] > 7:
            progress += 1.5
        if (r["dm"] or {}).get("h") == "iff":
            progress += 1
        progress = min(progress, 10)
        penalty = 3 if crypt and stage not in ("outside", "reported", "cryptid") else 0
        mates = len(und_set.get(set_of.get(M, ""), [])) if set_of.get(M) else 1
        together = 2 if mates >= 4 else (1 if mates >= 2 else 0)
        score = round(max(1, min(99, base + progress + together - penalty + bonus)), 1)

        out.append({
            "m": M, "id": r["id"], "fam": fam, "famname": fam_info.get("name", ""), "set": set_of.get(M, ""),
            "mates": mates, "stage": stage, "score": score, "route": route, "work": work,
            "kernel": kern, "map": ["", "iff", "conditional"][r["mt"]], "bound": r["bl"],
            "cryptid": crypt, "name": r["n"], "tc": r["tc"], "why": why, "next": nxt,
            "x": r["x"], "p": r["p"], "folder": r["f"],
            "odds": s.get("halting_odds"), "tier": be["tier"] if be else "",
            "board": be["title"] if be else "", "adj": bonus,
        })

    pk, _ = parked_by_machine(out)
    for x in out:
        it = pk.get(x["m"])
        x["parked"] = it["key"] if it else ""
        x["parked_title"] = it["title"] if it else ""
    # Parked machines keep their score but rank after every active one: the rank is the order of recommendation.
    out.sort(key=lambda x: (bool(x["parked"]), -x["score"], ORDER.index(x["stage"]), x["m"]))
    for i, x in enumerate(out, 1):
        x["rank"] = i

    attacks = []
    for a in ATTACKS:
        attacks.append(dict(a, pick=None, sel=[x for x in out if a["pick"](x)]))
    # Every lemma, pair and nearly entry of the one-lemma board is an attack of its own.
    seen = set()
    for x in out:
        be = board.get(x["m"])
        if not be or be["tier"] == "orbit" or be["title"] in seen:
            continue
        seen.add(be["title"])
        attacks.append(dict(key="board:" + be["title"], title=be["title"].rstrip("."),
                            route="nonhalt" if be["tier"] == "lemma" else "either", work="lean",
                            what=f"One-lemma board, {be['tier']} tier. {short(be.get('condition'), 420)}", need="",
                            sel=[y for y in out if board.get(y["m"]) is be]))
    res = []
    for a in attacks:
        ms = a["sel"]
        if not ms:
            continue  # settled since the attack was written
        active = [x for x in ms if not x["parked"]]
        res.append({"key": a["key"], "title": a["title"], "route": a["route"], "work": a["work"],
                    "what": a["what"], "need": a["need"], "machines": [x["m"] for x in ms],
                    "parked": "" if active else ms[0]["parked_title"],
                    "best": min((x["rank"] for x in (active or ms)), default=None)})
    res.sort(key=lambda a: (bool(a["parked"]), a["best"] or 10**6, -len(a["machines"])))
    return out, res


ODDS_ROUTE = {"verify": "certify the halt found", "hunt": "a halt hunt pays", "neither": "probably halts, out of reach",
              "proof": "a proof is the only route", "decode": "decode first", "model": "work out the model"}


def odds_md(out):
    """The halts-iff machines by their heuristic halting odds (the halting_odds field of status.json)."""
    rows = [x for x in out if x.get("odds")]
    if not rows:
        return []
    order = ["verify", "hunt", "neither", "proof", "model", "decode"]
    rows.sort(key=lambda x: (order.index(x["odds"]["route"]),
                             -(x["odds"]["log10_p_ever"] if x["odds"]["log10_p_ever"] is not None else -1e12),
                             {"power": 0, "regular": 0, "exact": 1, "walk": 2}.get(x["odds"]["target"], 3), x["m"]))
    L = ["## Halting odds of the undecided machines", "",
         f"{len(rows)} undecided machines carry a `halting_odds` field in `status.json`: the chance that the run "
         "ever halts if its residues or words behave like random ones, counted from the deepest point checked, and "
         "the chance of a halt within about 100 times the compute already spent. Heuristics, not results. Machines "
         "with odds near 1 are where a halt hunt pays, if the halt is in reach; machines with negligible odds can "
         "only be settled by a proof, which is most plausible where the halting set is a residue condition (target "
         "`power`) or the decoded run is regular (target `regular`). Route `decode` means no random model exists "
         "yet: the decode queue.", "",
         "| route | machine | P(ever halts) | next 100x compute | halting target | rank |",
         "|---|---|---|---|---|---:|"]
    for x in rows:
        o = x["odds"]
        L.append(f"| {ODDS_ROUTE.get(o['route'], o['route'])} | `{x['m']}` | {o['p_ever']} | {o['p_hunt']} | "
                 f"{o['target']} | {x['rank']} |")
    return L + [""]


def write_md(out, attacks):
    from collections import Counter
    c = Counter(x["stage"] for x in out)
    L = [f"# Ranking the undecided holdouts by closeness to a decision ({ASOF})", "",
         f"All **{len(out)}** holdouts that are undecided here (open, cryptid, or covered only by an outside proof not yet "
         "compiled), ranked by how close each is to being decided and what the next concrete step is, so that new "
         "compute and proof work goes to the likeliest wins. Written by [`rank.py`](rank.py) from what the repository "
         "records about each machine; machine-readable in [`ranking.json`](ranking.json); sortable page: "
         "[`pages/holdouts/ranking.html`](../pages/holdouts/ranking.html). The score is a judgement, not a probability "
         "and not a result.", "",
         "## How the score is made", "",
         "Each machine is put on one rung of a ladder of *what is left*, which sets the base score, and then gets up to "
         "10 points for work already proved (kernel-checked Lean claims beyond the three every folder starts with, a "
         "halts-iff map, a Lean no-halt bound past 10^7 steps) and up to 2 for undecided machines on the same table set "
         "(one proof often carries over). Cryptids off the halting route lose 3. The rung comes from the machine's "
         "family (`families.json`), the Collatz triage bucket (`tools/collatz/triage.json`), the number-theory tier "
         "(`tools/number-theory/ranking.json`) and, for a few machines, a judgement read from their README "
         "(`OVERRIDES` in `rank.py`).", "",
         "Two newer records then adjust it. The [one-lemma board](ONE_LEMMA_AWAY.md) (`one_lemma_away.json`) is the "
         "freshest statement of what is left: a machine in its lemma tier moves to at least *finite* and gains 4, pair "
         "2, nearly 1; the lemma-odds class of the entry adds 3 (S) down to -2 (F); an orbit-tier entry moves the "
         "machine to *Collatz-type*. The board entry also replaces older next-step text. The `halting_odds` field of "
         "each `status.json` ([HALTING_ODDS.md](HALTING_ODDS.md)) adds 4 for a halt hunt that pays (and moves a "
         "proved halts-iff map to the *halt hunt* rung), 15 for a halt to certify, -6 for a likely halt out of reach, "
         "and for proof routes +3 (targets `regular`, `blocked`), +2 (`receding`, `power`), -3 (`exact`, `walk`) or "
         "-6 (`coin`).", "",
         "Parked work ([`parked.json`](parked.json)) keeps its score but ranks after every active machine, and parked "
         "attacks are left out of the top 10.", "",
         "| rung | base | machines | meaning |", "|---|---:|---:|---|"]
    for k, (b, label, mean) in STAGES.items():
        L.append(f"| {label} | {b} | {c.get(k, 0)} | {mean} |")
    L += ["", "## Top 10 recommended attacks", "",
          "Each attack is one piece of work that would settle the machines listed with it: the hand-written family "
          "attacks of `rank.py` and every lemma, pair and nearly entry of the one-lemma board. Ordered by the "
          "best-ranked active machine it settles, then by how many it settles. Parked attacks are listed after.", ""]
    for i, a in enumerate([a for a in attacks if not a["parked"]][:10], 1):
        L.append(f"{i}. **{a['title']}** ({len(a['machines'])} machine{'s' if len(a['machines']) != 1 else ''}, "
                 f"{ROUTE[a['route']]}, {WORK[a['work']]}). {a['what']}" + (f" *Resource:* {a['need']}" if a["need"] else ""))
        for m in a["machines"]:
            L.append(f"   - [`{m}`]({m}/README.md)" if os.path.isdir(os.path.join(HERE, m)) else f"   - `{m}`")
    pk = load("holdouts/parked.json")
    L += ["", f"## Parked ({pk['asof']})", "", "Work deliberately not pursued for now, from [`parked.json`](parked.json). "
          "Its machines stay in the ranking, after the active ones.", "",
          "| parked work | since | machines here | parked attacks |", "|---|---|---:|---|"]
    for it in pk["items"]:
        n = sum(1 for x in out if x["parked"] == it["key"])
        pa = "; ".join([a["title"] for a in attacks if a["parked"] == it["title"]] + it.get("board", []))
        L.append(f"| {it['title']} | {it['since']} | {n} | {pa} |")
    active = [x for x in out if not x["parked"]]
    L += ["", "## The 40 closest active machines", "", "| rank | machine | score | what is left | route | next step |",
          "|---:|---|---:|---|---|---|"]
    for x in active[:40]:
        L.append(f"| {x['rank']} | `{x['m']}` | {x['score']} | {STAGES[x['stage']][1]} | {ROUTE[x['route']]} | "
                 f"{x['next'].replace('|', '/')} |")
    L += ["", f"The other {len(out) - 40} (of them {len(out) - len(active)} parked) are in the page and in "
          "`ranking.json`.", ""]
    L += odds_md(out)
    with open(os.path.join(HERE, "RANKING.md"), "w") as f:
        f.write("\n".join(L))


CSS = r"""
.wrap{max-width:1400px}
.ladder{display:grid;gap:6px}
.lrow{display:grid;grid-template-columns:minmax(0,15rem) minmax(0,1fr) 3rem;gap:10px;align-items:center;font-size:.85rem}
.lrow .bar{height:14px;background:var(--link);border-radius:3px;min-width:2px}
.lrow .num{font:500 .8rem var(--mono);text-align:right;color:var(--muted)}
.attacks{display:grid;gap:12px;grid-template-columns:repeat(auto-fit,minmax(320px,1fr))}
.att{border:1px solid var(--rule);border-radius:8px;padding:12px;display:grid;gap:8px;align-content:start;background:var(--paper)}
.att h3 b{font-family:var(--mono);color:var(--muted);margin-right:6px}
.att p{font-size:.88rem}
.att .ml{font-family:var(--mono);font-size:.7rem;display:grid;gap:2px;overflow-wrap:anywhere}
.att .ml a{color:var(--link)}
.att .rs{font-size:.82rem;color:var(--muted)}
.tw{overflow-x:auto;border:1px solid var(--rule);border-radius:8px}
table{border-collapse:collapse;width:100%;font-size:.82rem;background:var(--surface)}
th,td{padding:6px 8px;border-bottom:1px solid var(--rule);text-align:left;vertical-align:top}
th{position:sticky;top:0;background:var(--sunk);font:700 .7rem var(--mono);text-transform:uppercase;letter-spacing:.05em;cursor:pointer;white-space:nowrap;user-select:none}
th[aria-sort=ascending]::after{content:" ▲"} th[aria-sort=descending]::after{content:" ▼"}
td.m{font-family:var(--mono);font-size:.72rem;min-width:22rem;overflow-wrap:anywhere}
td.n{text-align:right;width:1%;font-family:var(--mono);white-space:nowrap}
td.nx{min-width:22rem;max-width:42rem}
td.wy{min-width:18rem;max-width:34rem;color:var(--muted)}
.sc{display:inline-block;min-width:2.6rem;padding:1px 6px;border-radius:4px;color:#fff;font:700 .75rem var(--mono);text-align:center}
.cols{font-size:.85rem;color:var(--muted)}
.hide-why td.wy,.hide-why th.wy{display:none}
select{padding:6px 8px;border:1px solid var(--rule);border-radius:6px;background:var(--paper);color:var(--ink);font:13px var(--body)}
@media (max-width:640px){.lrow{grid-template-columns:minmax(0,1fr) 2.6rem}.lrow .bar{grid-column:1/-1;grid-row:2}}
"""

BODY = r"""
<header style="display:grid;gap:10px">
 <p class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / <a href="index.html">holdouts</a> / closest to solved</p>
 <h1>Which holdouts are closest to being solved</h1>
 <p>Every one of the __N__ holdouts still undecided here (__ASOF__), ranked by how close it is to a decision and what
 the next concrete step is, so new compute and proof work goes to the likeliest wins. A machine's score starts from
 what is left to do (the rungs below) and gains up to 10 points for work already proved in Lean and 2 for undecided
 machines on the same table, which one proof often settles together; the <a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/holdouts/ONE_LEMMA_AWAY.md">one-lemma
 board</a> tier and each machine's halting odds then move it up or down, and parked work ranks after every active
 machine. The score is a judgement computed from what the repository records, <b>not a probability and not a result</b>.</p>
 <p>See also the <a href="families.html">families</a>, the <a href="collatz-family.html">Collatz triage</a>, the
 <a href="number-theory.html">number-theory bucket</a> and the <a href="index.html">holdout map</a>.</p>
</header>

<section class="panel">
 <h2>Top 10 recommended attacks</h2>
 <p>Each card is one piece of work that would settle the machines listed on it. Parked work is left out.</p>
 <div class="attacks" id="attacks"></div>
</section>

<section class="panel">
 <h2>What is left, machine by machine</h2>
 <div class="ladder" id="ladder"></div>
</section>

<section class="panel">
 <h2>The ranking</h2>
 <div class="controls">
  <input type="search" id="q" placeholder="Search a machine, id, family or step" aria-label="search the ranking">
  <select id="fs" aria-label="what is left"><option value="">every rung</option></select>
  <select id="fr" aria-label="route"><option value="">any route</option><option value="halt">halting</option><option value="nonhalt">non-halting</option><option value="either">either</option></select>
  <select id="fp" aria-label="parked"><option value="">active and parked</option><option value="a">active only</option><option value="p">parked only</option></select>
  <button class="chip" id="whytog" aria-pressed="true">show why</button>
 </div>
 <p class="cols">Click a column heading to sort. "Proved" counts kernel-checked Lean claims; "same table" is the number of
 undecided machines on the machine's table set (tables one transition apart, up to renaming and mirroring).</p>
 <p class="crumb" id="cnt" aria-live="polite"></p>
 <div class="tw" id="tw"><table id="tbl"><thead><tr>
  <th data-k="rank" aria-sort="ascending">#</th><th data-k="m">machine</th><th data-k="score">score</th><th data-k="stage">what is left</th>
  <th data-k="route">route</th><th data-k="work">work</th><th data-k="fam">family</th><th data-k="kernel">proved</th><th data-k="mates">same table</th>
  <th data-k="next">next step</th><th data-k="why" class="wy">why</th></tr></thead><tbody></tbody></table></div>
</section>

<footer>Generated by <code>holdouts/rank.py</code> from the index rows, every <code>status.json</code>,
<code>holdouts/families.json</code>, <code>holdouts/one_lemma_away.json</code>, <code>holdouts/parked.json</code>,
<code>tools/collatz/triage.json</code> and <code>tools/number-theory/ranking.json</code>;
the method is in <a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/holdouts/RANKING.md">holdouts/RANKING.md</a>.
Source: <a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer">github.com/fractal-geometry-explorer/busy-beaver-explorer</a>.</footer>
</main>
<script type="application/json" id="data">__DATA__</script>
<script>
const $ = id => document.getElementById(id);
const D = JSON.parse($("data").textContent);
const esc = s => String(s ?? "").replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"})[c]);
const ORDER = D.stages.map(s => s[0]);
const SN = Object.fromEntries(D.stages.map(s => [s[0], s[2]]));
const SM = Object.fromEntries(D.stages.map(s => [s[0], s[3]]));
const byM = Object.fromEntries(D.rows.map(r => [r.m, r]));
function scColor(v) { const t = Math.max(0, Math.min(1, v / 95)); return `hsl(${Math.round(215 - 75 * t)} ${Math.round(35 + 30 * t)}% ${Math.round(46 - 10 * t)}%)`; }
$("attacks").innerHTML = D.attacks.filter(a => !a.parked).slice(0, 10).map((a, i) => `<div class="att"><h3><b>${i + 1}</b>${esc(a.title)}</h3>
 <p class="rs">${a.machines.length} machine${a.machines.length === 1 ? "" : "s"} · ${esc(D.route[a.route])} · ${esc(D.work[a.work])}</p>
 <p>${esc(a.what)}</p>${a.need ? `<p class="rs"><b>Resource:</b> ${esc(a.need)}</p>` : ""}
 <details><summary>machines</summary><div class="ml">${a.machines.map(m => `<a href="${esc(byM[m].x)}">${esc(m)}</a>`).join("")}</div></details></div>`).join("");
const counts = {}; for (const r of D.rows) counts[r.stage] = (counts[r.stage] || 0) + 1;
const mx = Math.max(...Object.values(counts));
$("ladder").innerHTML = D.stages.map(([k, b, l, mean]) => `<div class="lrow" title="${esc(mean)}"><span><b>${esc(l)}</b> <span class="cols">base ${b}</span></span>
 <span class="bar" style="width:${100 * (counts[k] || 0) / mx}%"></span><span class="num">${counts[k] || 0}</span></div>`).join("");
for (const [k, , l] of D.stages) $("fs").insertAdjacentHTML("beforeend", `<option value="${k}">${esc(l)}</option>`);
let sortK = "rank", sortD = 1, q = "";
const key = (r, k) => k === "stage" ? ORDER.indexOf(r.stage) : r[k];
function table() {
  const fs = $("fs").value, fr = $("fr").value, fp = $("fp").value;
  const vs = D.rows.filter(r => (!fs || r.stage === fs) && (!fr || r.route === fr) &&
    (!fp || (fp === "p") === !!r.parked) &&
    (!q || (r.m + " " + r.id + " " + r.fam + " " + r.next + " " + r.name).toLowerCase().includes(q)))
    .sort((a, b) => { const x = key(a, sortK), y = key(b, sortK); return x < y ? -sortD : x > y ? sortD : a.rank - b.rank; });
  $("tbl").querySelector("tbody").innerHTML = vs.map(r => `<tr><td class="n">${r.rank}</td>
   <td class="m"><a href="${esc(r.x)}">${esc(r.m)}</a>${r.name ? `<br><b>${esc(r.name)}</b>` : ""}<br><span class="cols">bbchallenge ${r.id}</span></td>
   <td class="n"><span class="sc" style="background:${scColor(r.score)}">${r.score}</span>${r.parked ? `<br><span class="cols" title="${esc(r.parked_title)}">parked</span>` : ""}</td>
   <td title="${esc(SM[r.stage])}">${esc(SN[r.stage])}</td><td>${esc(D.route[r.route])}</td><td>${esc(D.work[r.work])}</td>
   <td title="${esc(r.famname)}">${esc(r.fam)}</td><td class="n">${r.kernel}${r.map ? `<br><span class="cols">map ${esc(r.map)}</span>` : ""}</td>
   <td class="n">${r.mates}</td><td class="nx">${esc(r.next)}</td><td class="wy">${esc(r.why)}</td></tr>`).join("");
  $("cnt").textContent = `${vs.length} of ${D.rows.length} machines shown.`;
  for (const th of document.querySelectorAll("th")) th.setAttribute("aria-sort", th.dataset.k === sortK ? (sortD > 0 ? "ascending" : "descending") : "none");
}
for (const th of document.querySelectorAll("th")) th.onclick = () => { const k = th.dataset.k; sortD = sortK === k ? -sortD : (["score", "kernel", "mates"].includes(k) ? -1 : 1); sortK = k; table(); };
$("q").oninput = e => { q = e.target.value.trim().toLowerCase(); table(); };
$("fs").onchange = table; $("fr").onchange = table; $("fp").onchange = table;
$("whytog").onclick = () => { const on = $("whytog").getAttribute("aria-pressed") !== "true"; $("whytog").setAttribute("aria-pressed", on); $("tw").classList.toggle("hide-why", !on); };
table();
</script>
</body>
</html>
"""


def write_page(out, attacks):
    data = {"stages": [[k, b, l, m] for k, (b, l, m) in STAGES.items()], "route": ROUTE, "work": WORK,
            "attacks": attacks,
            "rows": [{k: x[k] for k in ("rank", "m", "id", "score", "stage", "route", "work", "fam", "famname",
                                        "kernel", "map", "mates", "next", "why", "name", "x", "parked",
                                        "parked_title")} for x in out]}
    head = (build_overview.HEAD.replace("__TITLE__", "Holdouts closest to solved")
            .replace("__DESC__", "The undecided BB(6) holdouts ranked by how close each is to a decision, with the next concrete step for each and the top recommended attacks.")
            .replace("__CSS__", CSS))
    page = head + BODY.replace("__N__", str(len(out))).replace("__ASOF__", ASOF).replace(
        "__DATA__", json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/"))
    with open(os.path.join(REPO, "pages", "holdouts", "ranking.html"), "w") as f:
        f.write(page)


def main():
    out, attacks = rank()
    with open(os.path.join(HERE, "ranking.json"), "w") as f:
        json.dump({"_about": "Undecided holdouts ranked by closeness to a decision; written by holdouts/rank.py "
                             "(see RANKING.md). score: judgement from recorded facts, not a probability.",
                   "asof": ASOF, "stages": {k: {"base": b, "label": l, "meaning": m} for k, (b, l, m) in STAGES.items()},
                   "attacks": attacks,
                   "machines": [{k: v for k, v in x.items() if k not in ("x", "p")} for x in out]},
                  f, indent=1, ensure_ascii=False)
        f.write("\n")
    write_md(out, attacks)
    write_page(out, attacks)
    print(f"{len(out)} machines ranked; top: " + ", ".join(f"{x['m']} ({x['score']})" for x in out[:5]))


if __name__ == "__main__":
    main()
