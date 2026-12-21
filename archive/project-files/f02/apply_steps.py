import json,os,shutil
H='/home/user/busy-beaver-explorer/holdouts'
A='1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---'; Bm='1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---'
os.makedirs(f'{H}/{A}/c',exist_ok=True); shutil.copy('steps/steps.c',f'{H}/{A}/c/steps.c')
D={A:dict(lo='5.9 &times; 10<sup>24,266</sup>',hi='9.2 &times; 10<sup>24,266</sup>',lom='5.9·10^24266',him='9.2·10^24266',costs='4 or 8 steps for <code>0 &rarr; 1</code> (entered in C or F), 6 for <code>100</code>, 8 for <code>110</code>, 20 for <code>1010</code>',cm='4 or 8 (`0 -> 1`, entered in C or F), 6 (`100`), 8 (`110`), 20 (`1010`)',w=('178.4','274.6')),
   Bm:dict(lo='6.3 &times; 10<sup>24,266</sup>',hi='1.08 &times; 10<sup>24,267</sup>',lom='6.3·10^24266',him='1.08·10^24267',costs='4 or 8 steps for <code>0 &rarr; 1</code>, 6 or 8 for <code>100</code>, 10 for <code>110</code>, 22 or 24 for <code>1010</code> (entered in C or F)',cm='4 or 8 (`0 -> 1`), 6 or 8 (`100`), 10 (`110`), 22 or 24 (`1010`), entered in C or F',w=('190.3','323.1'))}
BEGIN='<!-- F02-steps:begin -->'; END='<!-- F02-steps:end -->'
for m,d in D.items():
    cdir='c' if m==A else f'../{A}/c'
    md=f"""{BEGIN}
## How many steps (computed, not proved)

Between **{d['lom']}** and **{d['him']}** steps from blank tape to the halt, that is {d['w'][0]}·2^80605 to {d['w'][1]}·2^80605.
A number with 24,267 digits (or 24,268); large, but an ordinary power, not a power tower.

Why: every visit costs a fixed number of the machine's own steps, apart from its nested visits: {d['cm']}
(the step numbers in the proofs of `lean/Visit.lean`). So the step count is the number of visits of each kind
times these costs. `{cdir}/steps.c` repeats the checker's pass for all 161,210 rounds and adds up the counts per
rule: in the completed rounds there are 5.9519·2^80605 visits each of the kinds `0 -> 1`, `100` and `1010` (the
largest single count is 2^80605, in round 161,210: the count in round r peaks at 2^(r/2)), and at most
2.1164·2^80605 more of each in the halting round, which stops part of the way through. The lower bound takes the
completed rounds at the cheaper cost, the upper bound adds the whole halting round at the dearer cost.

Status: computed. The program's word after 161,210 rounds agrees cell for cell with the word in
`VisitW161210.lean`, which the Lean segments check; the sums are kept as a mantissa and an exponent in floating
point (the bounds above are widened by 0.1% for that). The costs per rule are read from the symbolic execution;
Lean's theorems say "after some number of steps" and do not state the numbers. Nothing here is a Lean theorem.
{END}
"""
    p=f'{H}/{m}/README.md'; s=open(p).read()
    if BEGIN in s: s=s[:s.index(BEGIN)]+md.rstrip('\n')+s[s.index(END)+len(END):]
    else:
        e='<!-- F02-halt:end -->'; i=s.index(e)+len(e); s=s[:i]+'\n\n'+md.rstrip('\n')+s[i:]
    s=s.replace("The number of steps is not computed;\nit is astronomically large (the halt is in round 161,211, and the number of visits in a round grows exponentially with the round).","The number of steps is between "+d['lom']+" and "+d['him']+"\n(computed, see \"How many steps\" below).")
    s=s.replace("Open ends: the number of steps to the halt (the checker does not count them), and a","Open ends: a Lean proof of the step bounds (they are computed), and a")
    open(p,'w').write(s)
    st=json.load(open(f'{H}/{m}/status.json'))
    T="Between "+d['lo']+" and "+d['hi']+" steps"
    st['claims']=[c for c in st['claims'] if not c['title'].startswith('Between ')]
    lt=max(i for i,c in enumerate(st['claims']) if c['level']=='trusted' and c['title']!='Related holdouts')
    st['claims'].insert(lt+1,{"level":"trusted","title":T,
      "text":f"Computed, not proved: the machine halts after between {d['lo']} and {d['hi']} steps ({d['w'][0]}&middot;2<sup>80605</sup> to {d['w'][1]}&middot;2<sup>80605</sup>). Every visit costs a fixed number of steps of its own: {d['costs']}. A C program repeats the checker's pass for all 161,210 rounds and adds up the visits per rule (5.9519&middot;2<sup>80605</sup> of each main kind in the completed rounds, at most 2.1164&middot;2<sup>80605</sup> more in the halting round). Its final word agrees cell for cell with the word the Lean segments check; the sums are in floating point, and the bounds are widened by 0.1% for that.",
      "where":f"<code>c/steps.c</code> in <code>holdouts/{A}/</code>"})
    for c in st['claims']:
        if c['title']=="The machine halts from blank tape": c['text']=c['text'].replace(" The number of steps is not computed."," The number of steps is bounded separately (computed).")
    st['verdict']=[st['verdict'][0].split(' It halts after between')[0]+f" It halts after between {d['lo']} and {d['hi']} steps (computed, not proved)."]
    ex=st['explainer']
    ex['facts']=[f for f in ex['facts'] if 'steps' not in f['value']][:3]+[{"level":"trusted","value":"~10<sup>24,266</sup> steps","text":f"Between {d['lo']} and {d['hi']} (computed)."}]
    for sct in ex['sections']:
        if sct['id']=='haltproof':
            sct['html']=[h for h in sct['html'] if not h.startswith('<p><b>What is not known:') and not h.startswith('<p><b>How many steps')]
            sct['html'].append(f"<p><b>How many steps?</b> Between {d['lo']} and {d['hi']}: a number with about 24,267 digits, large but an ordinary power, not a power tower. Every visit costs a fixed number of the machine's own steps ({d['costs']}), so the step count is the number of visits times those costs, and the visits can be counted by the same one-pass shortcut: the largest count in round r is 2<sup>r/2</sup>, and over the whole run the visits of each main kind add up to about 6 to 8 times 2<sup>80605</sup>. The two bounds differ because the last round stops part of the way through and because the two forms of visit cost slightly different amounts. This number is <em>computed</em> (by a program whose final tape agrees with the one Lean checks), not proved.</p>")
    ex['lede']=ex['lede'].replace("Nobody could watch that happen: the number of steps is far beyond any direct simulation.","Nobody could watch that happen: it takes about 10<sup>24,266</sup> steps.")
    json.dump(st,open(f'{H}/{m}/status.json','w'),indent=1,ensure_ascii=False)
print('ok')
