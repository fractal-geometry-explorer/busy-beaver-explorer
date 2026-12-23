#!/usr/bin/env python3
"""program.py PHASES.json [--md]
Reads the counter loops of a run in order (written by `coarse.py --phases`) as a counter program.
- An *instruction* is a loop body (the sequence of landmark kinds it crosses). Its registers are the landmark
  lengths that move by a fixed step per round.
- *Exit*: a loop is said to end by exhaustion when a shrinking register ends within one step of the landmark
  threshold (below it the stretch is no longer a landmark, so the loop cannot be followed further), by the end of the
  run when it is the last loop, and otherwise for an unknown reason.
- *Hand-over*: each register at the start of a loop is matched to a register of the previous loop extrapolated one
  round past its end; it is *carried* when one is within TOL (default 12) of it, otherwise *new*.
Prints one JSON line of statistics and, with --md, a table of the loops."""
import sys, json, collections
d=json.load(open(sys.argv[1])); T=d['min']; ph=d['phases']; n0=d['tokens']; TOL=12
ins={}; rows=[]; prev=None; carried=new=0; exits=collections.Counter()
for k,p in enumerate(ph):
    num=[c for c in p['columns'] if not c['law'].startswith('glue')]
    reg=[c for c in num if c['law'].startswith('affine')]
    name=ins.setdefault(p['body'],f"I{len(ins)+1}")
    ex=[c for c in reg if c['step']<0 and c['last']<T+2*abs(c['step'])]   # affine/p steps are per copy on average
    last_loop = k==len(ph)-1
    why='exhausted' if ex else 'run end' if last_loop else 'unknown'
    exits[why]+=1
    starts=[c['first'] for c in num if c['first']>=T]
    c_=n_=0
    if prev is not None:
        ends=[c['last']+(c['step'] if c['law']=='affine' else 0) for c in prev]+[c['last'] for c in prev]
        for s in starts:
            if any(abs(s-e)<=TOL for e in ends): c_+=1
            else: n_+=1
        carried+=c_; new+=n_
    rows.append((name,p['copies'],p['tokens']/n0,sorted(set((c['first'],c['last'],c['law']) for c in reg)),why,c_,n_))
    prev=num
big=[r for r in rows]
res=dict(loops=len(ph),instructions=len(ins),share=round(sum(p['tokens'] for p in ph)/n0,4),exits=dict(exits),
         carried=carried,new=new,
         instruction_use={v:sum(1 for r in rows if r[0]==v) for v in ins.values()})
print(json.dumps(res))
if '--md' in sys.argv:
    print("| # | instruction | rounds | share | registers (start → end) | exit | carried / new |\n|---|---|---|---|---|---|---|")
    for k,(name,m,sh,regs,why,c_,n_) in enumerate(rows):
        # merge registers that move together (same start within 3 and same end within 3)
        g=[]
        for f,l,law in regs:
            if g and abs(g[-1][0]-f)<=3 and abs(g[-1][1]-l)<=3: continue
            g.append((f,l,law))
        print(f"| {k+1} | {name} | {m} | {100*sh:.1f}% | {', '.join(f'{f} → {l}' for f,l,_ in g)} | {why} | {c_} / {n_} |")
    for b,v in ins.items(): print(f"- {v} = `{b}`")
    for kname,w in d['kinds'].items():
        if any(kname+' ' in b+' ' or kname+'}' in b for b in ins): print(f"- {kname} = `{w}`")
