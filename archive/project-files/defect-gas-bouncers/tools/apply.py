import json,sys,os
sys.path.insert(0,'/root/w')
from viewer import section
B='/root/busy-beaver-explorer/holdouts/'
D=dict()
D['1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA']=dict(ns='H144929',cen='danger_1RB---_1RC1R.txt',words='00,11,000,111,0000,1111',nrules=18,
 coll="the head in state D, moving left, steps onto the right end of a block <code>000</code> that has a 1 beyond it: D, E and F each read a 0 and move left, and A reads the 1. This is exactly how the head turns at the blank left end (there the cell beyond is blank, A reads 0 and the head goes back right), so a halt needs a <code>000</code> inside the tape that the leftward head reaches in the wrong phase",
 table="A head moving left that reaches <code>000</code> in state D halts (4 steps); in state E it turns back and leaves <code>11111</code>. A head moving left that reaches <code>0000</code> in state E halts; in state D it turns back. Every other collision with <code>00</code>, <code>11</code>, <code>000</code>, <code>111</code>, <code>0000</code>, <code>1111</code> passes or turns back. A head moving right always turns back at <code>00</code>, <code>000</code> and <code>0000</code> (it absorbs <code>000</code> and leaves <code>00</code> from <code>0000</code>) and passes doubled 1s.",
 census="In 10<sup>10</sup> steps a head moving left reached a <code>000</code> once, at step 681,374,892, in state E, the safe phase (it turned back and left <code>11111</code>), and never reached a <code>0000</code>. Heads moving right met <code>000</code> 216 times and <code>0000</code> 157,284 times, always turning back. The frequent collisions are with single doubled cells (<code>11</code> 810,414 times from the left, <code>00</code> 566,159, …).",
 story="The one near miss: at step 681,374,780 a head moving left in state D met the pair <code>0011</code> (a doubled 0 two cells left of a doubled 1), merged it into <code>000</code> and turned back; the head turned again 25 cells to the right, and the next head moving left reached the new <code>000</code> in state E. In state D it would have halted.",
 merge="A <code>000</code> is not one of the gas's own particles (the gas is single doubled cells and blocks of four): it appears when two defects merge, and the next head moving right normally destroys it.",
 safe='E', bad='D', blk='000', dirw='left')
D['1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---']=dict(ns='H25733',cen='danger_1RB1RA_1LC0R.txt',words='00,11,000,111,0000,1111',nrules=18,
 coll="the head in state C, moving left, steps onto the right end of a block <code>000</code> that has a 1 beyond it: C, D and E each read a 0 and move left, and F reads the 1. This is exactly how the head turns at the blank left end (there the cell beyond is blank), so a halt needs a <code>000</code> inside the tape that the leftward head reaches in the wrong phase",
 table="A head moving left that reaches <code>000</code> in state C halts (4 steps); in state D it turns back and leaves <code>11111</code>. A head moving left that reaches <code>0000</code> in state D halts; in state C it turns back. Every other collision with <code>00</code>, <code>11</code>, <code>000</code>, <code>111</code>, <code>0000</code>, <code>1111</code> passes or turns back. A head moving right always turns back at <code>00</code>, <code>000</code> and <code>0000</code> and passes doubled 1s.",
 census="In 10<sup>10</sup> steps a head moving left reached a <code>000</code> once, at step 102,826,981, in state D, the safe phase, and never reached a <code>0000</code>. Heads moving right met <code>000</code> 286 times and <code>0000</code> 184,241 times, always turning back.",
 story="This is the same mechanism as in 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA, with the states renamed (C, D, E, F here for D, E, F, A there): the two tables of collisions match entry for entry.",
 merge="A <code>000</code> is not one of the gas's own particles: it appears when two defects merge, and the next head moving right normally destroys it.",
 safe='D', bad='C', blk='000', dirw='left')
D['1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF']=dict(ns='H51276',cen='danger_1RB0LF_1RC0R.txt',words='00,11,000,111,0000,1111',nrules=18,
 coll="the head in state B, moving right, steps onto the left end of a block <code>000</code> that has a 1 beyond it: B, C and D each read a 0 and move right, and E reads the 1. This is exactly how the head turns at the blank right end, so a halt needs a <code>000</code> inside the tape that the rightward head reaches in the wrong phase",
 table="A head moving right that reaches <code>000</code> in state B halts (4 steps); in state C it turns back and leaves <code>11111</code>. A head moving right that reaches <code>0000</code> in state C halts; in state B it turns back. Every other collision with <code>00</code>, <code>11</code>, <code>000</code>, <code>111</code>, <code>0000</code>, <code>1111</code> passes or turns back. A head moving left always turns back at <code>00</code>, <code>000</code> and <code>0000</code> and passes doubled 1s. It is the mirror image of 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA.",
 census="In 10<sup>10</sup> steps a head moving right reached a <code>000</code> twice, first at step 57,851, both times in state C, the safe phase, and never reached a <code>0000</code>. Heads moving left met <code>000</code> 354 times and <code>0000</code> 182,236 times, always turning back.",
 story="",
 merge="A <code>000</code> is not one of the gas's own particles: it appears when two defects merge, and the next head moving left normally destroys it.",
 safe='C', bad='B', blk='000', dirw='right')
D['1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB']=dict(ns='H138104',cen='danger_1RB0RA_1LC0R.txt',words='00,11,000,111,0000,1111,1100',nrules=21,
 coll="the head in state C, moving left, reads a 0 that has <code>11</code> to its left: C writes 0 and moves left, D reads the first 1, E the second and halts. In the leftward sweep C reads 1s, so C on a 0 means the head has just crossed a doubled 0: the halting collision is the block <code>1100</code> (a doubled 1 right next to a doubled 0) met by the leftward sweep. The sweep can reach that block only in state C, so every such meeting halts",
 table="A head moving left that reaches <code>1100</code> halts (4 steps; state C is the only phase it can arrive in). Every collision with the isolated defects <code>00</code>, <code>11</code>, <code>000</code>, <code>111</code>, <code>0000</code>, <code>1111</code> passes or turns back.",
 census="In 10<sup>10</sup> steps no head moving left met a block ending in <code>1100</code>. The block <code>11100</code> does occur, but only in front of heads moving right (93,078 times in state D, passing, and 35,648 times in state A, turning back), and both collisions turn it into <code>1110100</code>, so it is repaired before a head moving left can reach it. The gas near the slow right end is made of composite blocks (<code>000</code>, <code>1110100</code>, <code>11101000</code>, <code>000100</code>, …) rather than isolated doubled cells, so the table of isolated defects covers only part of it.",
 story="",
 merge="",
 safe='', bad='C', blk='1100', dirw='left')
for M,d in D.items():
    sp=json.load(open(B+M+'/status.json'))
    lead=f"<p><b>The halting collision.</b> {d['table']}</p><p>{d['census']} {d['merge']} {d['story']}</p>"
    html,R=section(M,d['words'].split(','),'/root/w/'+d['cen'],lead)
    ex=sp['explainer']
    secs=ex['sections']
    # halting section
    for s in secs:
        if s['id']=='halting':
            s['heading']='Where a halt can happen: one collision'
            s['html']=[f"<p>Lean proves (kernel, <code>lean/Collision.lean</code>, <code>halts_iff_collision</code>) that the machine halts from blank tape <b>if and only if</b> its run reaches one local configuration: {d['coll']}.</p>",
                       "<p>So the halting question is a question about the defect gas: does a travelling head ever meet that block in that phase? The next section is the table of all collisions of the head with single defects.</p>"]
        if s['id']=='proved':
            s['html'][0]=s['html'][0].replace('</ul>',f"<li><b>The halting collision</b> (<code>lean/Collision.lean</code>, kernel): halts from blank tape iff the run reaches the configuration described above (<code>halts_iff_collision</code>; the halting transition can only be reached through it, <code>back</code>).</li><li><b>Particle table</b> (<code>lean/Particles.lean</code>, kernel): {d['nrules']} window rules, one per defect, direction and phase, each proved by <code>rfl</code> for every tape around.</li></ul>")
            s['html'][1]="<p>The census of collisions and everything about the run's long-term behaviour is observation of the simulated run (trusted or heuristic). Nothing here decides halting.</p>"
        if s['id']=='next':
            if d['blk']=='000':
                s['html']=[f"<p><b>Next step (9 December 2026).</b> The question is now a phase question: show that a head moving {d['dirw']} never reaches a <code>000</code> in state {d['bad']} (nor a <code>0000</code> in the other phase). {d['merge']} An invariant that ties the phase of the head (its state in the 4-step rhythm of the sweep) to the position of the merged pair would prove that it never halts; a counterexample to such an invariant would point at the halting run.</p>"]
            else:
                s['html']=["<p><b>Next step (9 December 2026).</b> Show that the block <code>1100</code> never stands in front of a head moving left: the run only makes <code>11100</code> in front of heads moving right, which turn it into <code>1110100</code>. That needs the composite blocks of the slow right end (<code>1110100</code>, <code>11101000</code>, <code>000100</code>) as particles, with their own collision table.</p>"]
    ids=[s['id'] for s in secs]
    secs=[s for s in secs if s['id']!='particles']
    i=[s['id'] for s in secs].index('halting')
    secs.insert(i+1,dict(id='particles',eyebrow='Particles',heading='The collision table of the head and the defects',html=[html]))
    ex['sections']=secs
    # facts
    ex['facts']=[f for f in ex['facts'] if 'collision' not in f['text']]
    ex['facts'].insert(0,dict(level='kernel',value='one collision',text=f"Halts iff a head meets <code>{d['blk']}</code> in state {d['bad']} ({'moving ' + d['dirw']})."))
    # claims
    cl=[c for c in sp['claims'] if not c['title'].startswith(('Halts if and only if','Particle table','Census of collisions'))]
    k=len(cl)-1 if cl[-1]['level']=='open' else len(cl)
    new=[dict(level='kernel',title='Halts if and only if the run reaches the halting collision',
              text=f"The machine halts from blank tape exactly when its run reaches this configuration: {d['coll']}. The halting transition can only be reached through it (<code>back</code>), and from it the machine halts at once (<code>collision_halts</code>).",
              where="<code>halts_iff_collision</code>, <code>lean/Collision.lean</code>"),
         dict(level='kernel',title=f"Particle table: {d['nrules']} collision rules",
              text=f"Each collision of the travelling head with an isolated defect, for every defect among {', '.join('<code>'+w+'</code>' for w in d['words'].split(','))}, both directions and every phase the head can arrive in, is a window rule proved by <code>rfl</code> for every tape around. {d['table']}",
              where="<code>lean/Particles.lean</code> (generated by <code>tools/defectgas/genlean.py</code>)"),
         dict(level='trusted',title='Census of collisions in the first 10<sup>10</sup> steps',
              text=d['census']+(' '+d['story'] if d['story'] else ''),
              where=f"<code>g++ -O2 -o tools/defectgas/clhit tools/defectgas/clhit.cpp && python3 tools/defectgas/census.py {M} 10000000000</code>")]
    cl[k:k]=new
    if cl[-1]['level']=='open':
        cl[-1]['text']=f"Not known. Lean reduces it to one question: does the run ever reach the halting collision (a head moving {d['dirw']} meeting <code>{d['blk']}</code> in state {d['bad']})? " + (secs[[s['id'] for s in secs].index('next')]['html'][0].replace('<p>','').replace('</p>','') if 'next' in [s['id'] for s in secs] else '')
    sp['claims']=cl
    sp['verdict'][1]=f"Lean proves that it halts if and only if a head meets <code>{d['blk']}</code> in state {d['bad']} (kernel), the {d['nrules']} collisions of the head with single defects, no halt in the first 10<sup>7</sup> steps and 8 shift rules of the sweeps; the census of collisions and the rest of the description are observation of the run, marked as such."
    ho=sp['halting_odds']
    ho['model']=f"A bouncer over a 10 background with a gas of defects. Lean: it halts iff a head moving {d['dirw']} meets {d['blk']} in state {d['bad']}; the gas dynamics are not decoded, so there is no model of how often that happens. In 10^10 steps the dangerous block was met {'only in the safe phase' if d['safe'] else 'never'}."
    sp['asof']='Status as of 9 December 2026.'
    json.dump(sp,open(B+M+'/status.json','w'),indent=1,ensure_ascii=False); open(B+M+'/status.json','a').write('\n')
    print(M,'ok',len(R))
