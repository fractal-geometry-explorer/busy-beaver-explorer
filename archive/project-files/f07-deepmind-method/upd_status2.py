"""Rewrite the T4 sections of the three T4 holdouts (status.json, README) with the right start states, and record
the Coq halting proof of 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---. usage: upd_status2.py C_FAST C_BITS D_FAST D_BITS"""
import json, sys, re
REPO = '/home/user/busy-beaver-explorer'
CF, CB, DF, DB = sys.argv[1:5]
MS = {'B': '1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---', 'C': '1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---',
      'D': '1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---'}
MIR = {'B': True, 'C': True, 'D': False}
R = {'B': {'valsteps': '3&times;10<sup>10</sup>', 'valsteps_md': '3·10¹⁰'},
     'C': {'valsteps': '1.2&times;10<sup>10</sup>', 'valsteps_md': '1.2·10¹⁰ (9.7·10¹⁰ before the fast right sweep was added)',
           'fast': CF, 'cells': f'about 2<sup>{CB}</sup>', 'cells_md': f'about 2^{CB}'},
     'D': {'valsteps': '3&times;10<sup>10</sup>', 'valsteps_md': '3·10¹⁰', 'fast': DF, 'cells': f'about 2<sup>{DB}</sup>',
           'cells_md': f'about 2^{DB}'}}
ASOF, DATE = 'Status as of 18 November 2026.', '18 November 2026'
LEAN = 'holdouts/1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---/lean/T4Rules.lean'
SIB = '1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---'
COQ = 'holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---/coq'
def how(x): return 'mirrored and with its states renamed' if MIR[x] else 'with its states renamed'
def para(start):
    others = ', '.join(f'<code>{MS[x]}</code> (state {x})' for x in 'BCD' if x != start)
    return (f"<p>This machine's table, {how(start)}, is <code>1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---</code> "
            f"started in state {start}; {others} are the same table started in the other two states. "
            f"It differs in the single transition F0 from the table of <code>{SIB}</code>, which DeepMind proved halts "
            f"(busycoq PR 93) with a fast engine: an evaluator over run-length tapes of macro words whose every step is proved "
            f"sound in Coq. All of that engine's rules hold for this table except four, the ones that pass through F0. In those, "
            f"where DeepMind's machine ends in the configuration <code>&lt;C 100</code>, this one ends in <code>&lt;B 1</code> with "
            f"<code>11</code> more on the right; on the digit words <code>D n = 1 (11)^n 00</code> of the engine, this moves a "
            f"carry from the digit on the left to the digit on the right.</p>")
def para2(start):
    if start == 'B':
        return ("<p>We changed the engine at every place that uses one of the four rules (<code>tools/coq/t4engine</code>), "
                "extracted it from Coq to OCaml and ran it from blank tape; it agrees with direct simulation through "
                "3&times;10<sup>10</sup> machine steps. After 261,156 engine steps, on a tape of about 2<sup>2410</sup> "
                "cells, it stops with the head in state F on a 1: the machine halts. We then redid PR 93's soundness proofs "
                "for the four changed rules and everything built on them, so the run is a Coq theorem: <code>halt : halts tm c0</code> "
                f"on busycoq's definitions, with no axioms (<code>{COQ}</code>; Coq 8.18.0 checks it in about 33 minutes). "
                "The machine's own step count is not computed.</p>")
    r = R[start]
    return (f"<p>We changed the engine at every place that uses one of the four rules (<code>tools/coq/t4engine</code>), "
            f"extracted it from Coq to OCaml and ran it from blank tape. After each engine step a direct simulation must reach "
            f"exactly the engine's configuration; it does for every step checked, through {r['valsteps']} machine steps. "
            f"The engine then ran {r['fast']} of its steps, to a tape of {r['cells']} written cells, without halting and "
            f"without meeting a configuration it has no rule for. The changed engine is not a proof: only the four basic "
            f"rules are proved (in Lean), and the rest is DeepMind's design checked by simulation. The same table started in "
            f"state B halts, and there the engine became a Coq proof (<code>{COQ}</code>); a halt here would become one the "
            f"same way.</p>")
for start, m in MS.items():
    p = f'{REPO}/holdouts/{m}/status.json'
    d = json.load(open(p))
    d['claims'] = [c for c in d['claims'] if not (c['title'].startswith("The four rules where") or c['title'].startswith("DeepMind's engine, changed")
                                                    or c['title'].startswith("The machine halts (Coq"))]
    new = []
    if start == 'C':
        new.append({"level": "kernel",
            "title": "The four rules where it departs from DeepMind's halting sibling",
            "text": f"For every tape on either side and every count, the four macro rules of DeepMind's engine for <code>{SIB}</code> that pass through F0 hold here in a changed form: each ends in state D with <code>11</code> more on the right instead of in state A (collision, collide, finish and defect: 10, 39, 2b+9 and 8m+39 steps).",
            "where": "<code>t4_collision</code>, <code>t4_collide</code>, <code>t4_finishP</code>, <code>t4_defect0</code>, <code>lean/T4Rules.lean</code>"})
    elif start == 'D':
        new.append({"level": "trusted",
            "title": "The four rules where it departs from DeepMind's halting sibling",
            "text": f"The four changed macro rules are proved in Lean for <code>{MS['C']}</code>, the same table started in state C; they are statements about the table, so they hold here after the renaming of states, which is not itself checked in Lean.",
            "where": f"<code>{LEAN}</code>"})
    if start == 'B':
        new.append({"level": "kernel", "title": "The machine halts (Coq, on busycoq's definitions)",
            "text": "<code>halt : halts tm c0</code>, with busycoq's <code>TM</code>, <code>halts</code> and <code>c0</code> and <code>tm</code> this machine's table. "
                    "It is DeepMind's proof of busycoq PR 93 for the table one transition away, changed for this one: the four base rules that pass through F0 "
                    "are restated and proved, and every lemma and engine case built on them is redone (the collision and defect calls, the returns, "
                    "the immediate defects, the collisions and the fast right sweep, which gets one more guard). The run of the proved engine from blank tape, "
                    "261,156 engine steps to a configuration with the head in F on a 1 (a tape of about 2<sup>2410</sup> cells), is one evaluation "
                    "checked by Coq's kernel (<code>run_ok</code>). <code>Print Assumptions halt</code>: closed under the global context. Coq 8.18.0, about 33 minutes.",
            "where": f"<code>halt</code>, <code>{COQ}/H155900.v</code> (generated by <code>tools/coq/t4engine/proof</code>)"})
    else:
        r = R[start]
        new.append({"level": "heuristic",
            "title": f"DeepMind's engine, changed for this table, runs {r['fast']} steps without a halt",
            "text": f"The engine of busycoq PR 93, with the four rules changed and extracted to OCaml, agrees with direct simulation through {r['valsteps']} machine steps and then runs {r['fast']} engine steps from blank tape (to {r['cells']} written cells) without halting and without a gap. Observed, not proved.",
            "where": "<code>tools/coq/t4engine</code> (<code>run " + start + "</code>, <code>validate " + start + "</code>)"})
    cl = d['claims']
    k = next((i for i, c in enumerate(cl) if c['level'] == 'open'), None)
    if start == 'B':
        cl = [c for c in cl if c['level'] != 'open']
        k = next(i for i, c in enumerate(cl) if c['title'] == 'Related holdouts')
    d['claims'] = cl[:k] + new + cl[k:]
    secs = [s for s in d['explainer']['sections'] if s.get('id') != 'deepmind-engine']
    k = next(i for i, s in enumerate(secs) if s.get('id') == 'halt')
    secs.insert(k, {"id": "deepmind-engine", "eyebrow": "DeepMind's engine",
                    "heading": "It halts: DeepMind's proof for the neighbouring table, changed for this one" if start == 'B' else "One transition away from a proved halt",
                    "html": [para(start), para2(start)]})
    d['explainer']['sections'] = secs
    if start == 'B':
        d['decision'] = 'halts'; d['decision_level'] = 'coq'
        old = d['verdict'][0]
        if old.startswith('<b>The question is open.</b>'):
            old = '<b>What it does.</b>' + old[len('<b>The question is open.</b>'):]
            d['verdict'] = [("<b>It halts</b>, proved in Coq (theorem <code>halt : halts tm c0</code> on busycoq's definitions, no axioms). "
                             "The proof is DeepMind's fast engine of busycoq PR 93, built for the table one transition away, with the four rules "
                             "that pass through that transition changed and every proof built on them redone. Run from blank tape, the proved engine "
                             "reaches a halting configuration (F on a 1) after 261,156 of its steps, on a tape of about 2<sup>2410</sup> cells; "
                             "no simulator could get there step by step.")] + [old] + d['verdict'][1:]
        d['intro'] = ["This six-state, two-symbol Turing machine, one of the holdouts of the BB(6) search, halts when started on a blank tape. "
                      "The halt is a Coq theorem on busycoq's definitions: an engine over macro words, every step of it proved sound, runs from "
                      "the blank tape to a halting configuration, and Coq's kernel checks that run. This page lists what has been established "
                      "about the machine, sorted by what each result rests on."]
        if 'Halts' not in d['summary'][:10]:
            d['summary'] = ("Halts, proved in Coq (DeepMind's PR 93 engine changed for this table; 261,156 engine steps to a halt on a tape of about 2^2410 cells). "
                            + d['summary'].replace("It halts only if state B ever reads 0 1 1 1; not seen in 7.9x10^14 steps of an exact accelerated simulation.",
                                                   "It halts when state B reads 0 1 1 1, which does not happen in the first 7.9x10^14 steps."))
        e = d['explainer']
        e['lede'] = ("It halts. The head sweeps over a counter and a list of runs of 1s; in every epoch each group of runs is halved and moved up one length, "
                     "and the counter is rebuilt, so that everything grows by 5/4 every two epochs. Far beyond any direct simulation, state B reads "
                     "<code>0 1 1 1</code> and the machine stops: a Coq proof built on DeepMind's engine for a neighbouring table shows it.")
        e['facts'] = [f for f in e['facts'] if f.get('value') != 'halts']
        e['facts'].insert(0, {"level": "kernel", "value": "halts", "text": "A Coq theorem on busycoq's definitions; the engine needs 261,156 steps, the tape grows to about 2<sup>2410</sup> cells."})
        for s in e['sections']:
            if s.get('id') == 'halt':
                s['html'] = [h for h in s['html'] if 'class="t4halt"' not in h]
                s['html'].append("<p class=\"t4halt\">It does happen. The run of the proved engine reaches B reading <code>0 1 1 1</code> after 261,156 "
                                 "engine steps, when the tape holds about 2<sup>2410</sup> cells (see DeepMind's engine above).</p>")
        chk = [c for c in d['check'] if 'coq/build.sh' not in c and 't4engine/proof' not in c]
        chk += [f"sh {COQ}/build.sh /path/to/busycoq      # the Coq proof; a checkout of busycoq's BB6 branch; about 33 minutes",
                "sh tools/coq/t4engine/proof/build.sh /path/to/busycoq fast      # regenerate H155900.v from PR 93's file (fast: final run admitted)"]
        d['check'] = chk
    d['asof'] = ASOF
    open(p, 'w').write(json.dumps(d, indent=1, ensure_ascii=False) + '\n')
    print('updated', m)
for start, m in MS.items():
    p = f'{REPO}/holdouts/{m}/README.md'
    s = open(p).read()
    s = re.sub(r"## DeepMind's engine, changed for this table.*?(?=## Pages)", '', s, flags=re.S)
    lean = ("The four rules are proved in Lean in `lean/T4Rules.lean` (`t4_collision`, `t4_collide`, `t4_finishP`, `t4_defect0`)."
            if start == 'C' else f"The four rules are proved in Lean for {MS['C']}, the same table started in state C (`{LEAN}`).")
    if start == 'B':
        tail = ("`tools/coq/t4engine` patches the engine for this, extracts it to OCaml and runs it. It agrees with direct simulation "
                "through 3·10¹⁰ steps. From blank tape it stops after 261,156 engine steps, on a tape of about 2^2410 cells, with the "
                "head in state F on a 1: **the machine halts.** `tools/coq/t4engine/proof` redoes PR 93's soundness proofs for the changed "
                "rules, so this is a Coq theorem, `halt : halts tm c0` on busycoq's definitions with no axioms: see [`coq/`](coq/README.md) "
                "(Coq 8.18.0, about 33 minutes).\n\n")
    else:
        r = R[start]
        tail = (f"`tools/coq/t4engine` patches the engine for this, extracts it to OCaml and runs it. It agrees with direct "
                f"simulation through {r['valsteps_md']} steps. It then ran {r['fast']} engine steps from blank tape, to a tape of "
                f"{r['cells_md']} written cells, with no halt and no configuration outside its rules. This is evidence, not a proof: "
                f"only the four basic rules are proved, and the patched engine is checked by simulation. The same table started in "
                f"state B halts, proved in Coq this way ({MS['B']}).\n\n")
    sec = (f"## DeepMind's engine, changed for this table ({DATE})\n\n"
           f"This machine is the table `1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---` started in state {start}, {('mirrored and renamed' if MIR[start] else 'with its states renamed')}. "
           f"That table differs in F0 alone from the table of {SIB}, which DeepMind proved halts in busycoq PR 93 with a fast "
           f"engine over macro words. Four of the engine's rules pass through F0; here each ends in state B (source naming) with "
           f"`11` more on the right, where DeepMind's ends in state C. {lean}\n\n" + tail)
    s = s.replace('## Pages', sec + '## Pages', 1)
    open(p, 'w').write(s)
    print('readme', m)
