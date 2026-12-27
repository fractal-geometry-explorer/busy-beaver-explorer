"""Write holdouts/HALT_SHAPES.md: DeepMind's halting shapes against the two lists of near misses kept here.

usage: python3 tools/outside/halt_shapes/page.py [--check]

Reads shapes.json (written by shapes.py), verdicts.json (written by hand, one entry per title of the "one lemma away"
board), holdouts/one_lemma_away.json and holdouts/HALT_SIDE.md. section(machine) is the part of a machine's OUTSIDE.md
that folders.py includes. --check only compares verdicts.json with the board.
"""
import collections
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(HERE))), "holdouts")
sys.path.insert(0, HOLD)
import gen  # noqa: E402

SHOW = 8
KINDS = {
    "used": "used in a proof",
    "iff": "same as our halts-iff",
    "same": "already in our reduction",
    "one-way": "end of a case we reduce to",
    "warning": "shows that form alone cannot prove it",
    "no help": "does not touch the missing piece",
    "not decoded": "no tape obtained",
}


def load(*p):
    with open(os.path.join(*p)) as f:
        return json.load(f)


DATA = load(HERE, "shapes.json")
M = DATA["machines"]
VERDICTS = load(HERE, "verdicts.json")
BOARD = [(e["title"], e["tier"], [m if isinstance(m, str) else m["m"] for m in e["machines"]])
         for e in load(HOLD, "one_lemma_away.json")["entries"]]
STEPS = "3·10^8" if DATA["steps"] == 300_000_000 else f"{DATA['steps']:,}"


def sides():
    """machine -> ends of the tape where it can halt, from HALT_SIDE.md"""
    out = {}
    with open(os.path.join(HOLD, "HALT_SIDE.md")) as f:
        for line in f:
            z = re.match(r"\| `([^`]+)` \| ([LR, ]+) \|", line)
            if z:
                out[z.group(1)] = z.group(2).split(", ")
    return out


SIDES = sides()


def show(k):
    q, left, head, right = k[:4]
    w = [*reversed(left), "ABCDEF"[q] + ">", str(head), *right]
    return " ".join(w) if len(w) <= 26 else "".join(reversed(left)) + f" {'ABCDEF'[q]}> {head}{right}"


def at_end(m, k):
    """can this shape halt on a cell the head has never visited, at an end HALT_SIDE names for m?"""
    q, p = k[0], 0
    start = {0: k[2]}
    start.update({-1 - i: int(c) for i, c in enumerate(k[1])})
    start.update({1 + i: int(c) for i, c in enumerate(k[3])})
    t, seen, rows = dict(start), set(), m.split("_")
    while True:
        a = rows[q][3 * t[p]:3 * t[p] + 3]
        if a == "---":
            break
        seen.add(p)
        t[p] = int(a[0])
        p += 1 if a[1] == "R" else -1
        q = ord(a[2]) - 65
    return p not in seen and not t[p] and any(
        not any(c for x, c in start.items() if (x > p if s == "R" else x < p)) for s in SIDES[m])


def miss(s):
    if s["wrong"] == 99:
        return "never in this state on this cell"
    n = len(s["culprits"])
    if n == 0:
        return "never in this state on this cell"
    t = f"{s['wrong']} of {n} cells wrong, {s['times']:,} times".replace(' 1 times', ' once')
    c = [i for i, x in enumerate(s["culprits"]) if x]
    if s["wrong"] == 1 and n > 1 and len(c) == 1:
        left = len(s["shape"][1])
        i = c[0]
        t += f"; always the cell {i + 1 if i < left else i - left + 1} to the {'left' if i < left else 'right'}"
    return t


def titles(m):
    return [(t, VERDICTS[t]) for t, _, ms in BOARD if m in ms and t in VERDICTS]


def section(m):
    """lines for OUTSIDE.md"""
    x = M.get(m)
    if not x:
        return []
    out = ["### Tapes they prove halting", ""]
    if x["shapes"]:
        out += ["Shapes taken from their statements \"this tape halts\": the machine halts from every tape that holds one, "
                "whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last "
                f"column is the closest that the first {STEPS} steps from blank tape came.", "",
                "| shape | steps to the halt | closest approach | their statement |", "|---|---|---|---|"]
        for s in x["shapes"][:SHOW]:
            out.append(f"| `{show(s['shape'])}` | {s['steps_to_halt']} | {miss(s)} | " +
                       ", ".join(f"`{n}`" for n in s["from"][:2]) + (" and others" if len(s["from"]) > 2 else "") + " |")
        out.append("")
        if x["distinct_shapes"] > SHOW:
            out += [f"{x['distinct_shapes'] - SHOW} longer shapes from the same statements are left out.", ""]
        out.append("- " + ("**Complete:** every halt passes one of these shapes (backward search from the undefined "
                           "transition), so the machine halts exactly when it reaches one." if x["complete"] else
                           "Not shown to be complete: there may be other ways to halt."))
    bad = [(n, s) for n, s in x["statements"].items() if not s.get("shapes")]
    if bad:
        out.append("- No tape obtained from: " + ", ".join(f"`{n}`" for n, _ in bad[:12]) +
                   (f" and {len(bad) - 12} more" if len(bad) > 12 else "") + ". Read them in their file.")
    ts = titles(m)
    for t, v in ts:
        out.append(f"- Against our open condition \"{t}\": {KINDS[v['kind']]}. {v['text']}")
    if m in SIDES and x["shapes"]:
        ends = " or ".join({"L": "left", "R": "right"}[s] for s in SIDES[m])
        out.append(f"- This machine can only halt on untouched tape at the {ends} end (`holdouts/HALT_SIDE.md`), so a shape "
                   "matters only when it stands at that end. " + (
                       "Every shape listed can stand there, so none is ruled out." if all(at_end(m, s["shape"]) for s in x["shapes"])
                       else "Some of the shapes cannot stand there and never occur."))
    if not ts and m not in SIDES:
        out.append("- It is on neither of our two lists of near misses, so there was no stated condition to compare with.")
    out += ["", "Method and limits: [`holdouts/HALT_SHAPES.md`]("
            + ("../holdouts/" if m in gen.STUDIED else "../") + "HALT_SHAPES.md).", ""]
    return out


def write():
    st = [s for x in M.values() for s in x["statements"].values()]
    got = [m for m in M if M[m]["shapes"]]
    on = [(t, tier, [m for m in ms if m in M]) for t, tier, ms in BOARD if t in VERDICTS]
    board = {m for _, _, ms in on for m in ms}
    sd = [m for m in got if m in SIDES]
    near = [s for m in got for s in M[m]["shapes"]]
    ones = [s for s in near if s["wrong"] == 1 and len(s["culprits"]) > 1]
    fixed = [s for s in ones if sum(1 for c in s["culprits"] if c) == 1]
    kinds = collections.Counter(VERDICTS[t]["kind"] for t, _, _ in on)
    ruled = sum(not at_end(m, s["shape"]) for m in sd for s in M[m]["shapes"])

    def link(m):
        return f"[`{m}`]({'../' + gen.STUDIED[m] if m in gen.STUDIED else m}/OUTSIDE.md)"

    out = ["# DeepMind's halting shapes against our near misses", "",
           "*Written by `tools/outside/halt_shapes/page.py`; edit `verdicts.json` there, not this file.*", "",
           f"DeepMind's files name tapes that halt. For {len(M)} machines there are {len(st)} statements that say only that. "
           f"{sum('tapes' in s for s in st)} of them, on {len(got)} machines, were turned into **halting shapes**: a state, the "
           "cell under the head and a few cells on each side, from which the machine halts whatever else is on the tape. Here "
           "they are compared with the two lists of near misses kept here: the conditions in "
           "[`ONE_LEMMA_AWAY.md`](ONE_LEMMA_AWAY.md) and the machines in [`HALT_SIDE.md`](HALT_SIDE.md). Each machine's own "
           "shapes are in its `OUTSIDE.md`.", "",
           "## Result", "",
           f"- **One match closed a gap.** For {link('1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE')} it is now proved in Lean that "
           "the machine halts from blank tape if and only if B meets 0 0 1. Before, \"there is no other way in\" rested on "
           "reading the table.",
           f"- **No machine is decided.** On the other {len(on) - 1} board entries with such statements the shapes are the last "
           "moves of a halt our reduction already describes, or examples that warn against a kind of proof, or do not touch "
           "the missing piece. The reason is given for each entry below.",
           f"- **{kinds['warning']} entries carry a warning**: DeepMind shows that tapes of the right form do halt, so only the "
           "sizes that occur in the run can prove the condition.",
           f"- **Untouched tape.** {len(sd)} of the {len(SIDES)} machines that can only halt on untouched tape have shapes. " + (
               "Every one of these shapes can stand at the end of the tape where a halt is possible, so none is ruled out."
               if not ruled else f"{ruled} of these shapes cannot stand at the end where a halt is possible."),
           f"- **For {sum(M[m]['complete'] for m in got)} of the {len(got)} machines the shapes are complete**: a backward search "
           "from the undefined transition shows that every halt passes one of them. To hunt for a halt, or to rule one out, it is "
           "enough to look for these shapes.",
           f"- **No run reached a shape** in its first {STEPS} steps. {sum(s['wrong'] == 1 for s in near):,} of the {len(near):,} "
           f"shapes followed were missed by a single cell. That is common and not a sign of a near halt: most shapes have only "
           f"one to four cells beside the head. For {len(fixed)} shapes of two or more cells it was always the same cell that was "
           "wrong, which makes that cell a candidate for a small lemma.", "",
           "## How sure this is", "",
           "- Lean: only the theorem in the first point. Everything else is computation.",
           "- A shape comes from running a tape, so \"this shape halts\" is checked by direct simulation. "
           f"In {sum('tapes' in s and s['halt'] == s['tapes'] for s in st)} statements every sampled tape halts. In the other "
           f"{sum('tapes' in s and s['halt'] < s['tapes'] for s in st)} a hypothesis was dropped because Lean could not decide it "
           "on samples; the tapes that do not halt were discarded.",
           "- A statement about a whole family of tapes gives only the members that were sampled (up to 200), so its longer "
           "shapes are missing.",
           f"- {sum('tapes' not in s for s in st)} statements gave no tape; they are named in the machines' `OUTSIDE.md`.",
           f"- The closest approach was measured for the 30 shortest shapes of each machine with at most 60 cells a side.", "",
           "## Board entries", "",
           "Entries of the \"one lemma away\" board on which at least one machine has such a statement. \"Complete\" counts the "
           "machines whose shapes are complete.", ""]
    for kind, label in KINDS.items():
        rows = [r for r in on if VERDICTS[r[0]]["kind"] == kind]
        if not rows:
            continue
        out += [f"### {label[0].upper() + label[1:]} ({len(rows)})", ""]
        texts = {VERDICTS[r[0]]["text"] for r in rows}
        if len(texts) == 1 and len(rows) > 1:
            out += [texts.pop(), "", "| entry | tier | machines | complete |", "|---|---|---|---|"]
            one = True
        else:
            out += ["| entry | tier | machines | complete | what the shapes give |", "|---|---|---|---|---|"]
            one = False
        for t, tier, ms in rows:
            row = f"| {t} | {tier} | " + "<br>".join(map(link, ms)) + f" | {sum(bool(M[m]['complete']) for m in ms)} of {len(ms)} |"
            out.append(row if one else row + f" {VERDICTS[t]['text']} |")
        out.append("")
    rest = [m for m in sd if m not in board]
    out += ["## Machines only on the untouched-tape list", "",
            f"{len(rest)} machines are on that list and not on the board. For them no condition is stated here that a shape could "
            "prove. A shape says what the tape's end must look like when the head arrives there; the list already says that the "
            "head must arrive there.", ""]
    out += [f"- {link(m)}: `{show(M[m]['shapes'][0]['shape'])}`" + (
        f" and {M[m]['distinct_shapes'] - 1} more" if M[m]["distinct_shapes"] > 1 else "") +
        ("" if M[m]["complete"] else " (not complete)") for m in rest]
    out += ["", "## Machines whose shapes are not complete", "",
            "Either there are other ways to halt, or the statement is about a family and only some members were sampled.", ""]
    out += [f"- {link(m)}" for m in got if not M[m]["complete"]]
    with open(os.path.join(HOLD, "HALT_SHAPES.md"), "w") as f:
        f.write("\n".join(out).rstrip() + "\n")
    print(len(M), "machines,", len(on), "board entries,", dict(kinds), "; untouched list:", len(sd), "ruled out:", ruled,
          "only there:", len(rest), "; fixed cell:", len(fixed))


def check():
    want = {t for t, _, ms in BOARD if any(m in M for m in ms)}
    assert want == set(VERDICTS), want ^ set(VERDICTS)
    assert all(v["kind"] in KINDS and v["text"] for v in VERDICTS.values())


if __name__ == "__main__":
    check()
    if "--check" not in sys.argv:
        write()
