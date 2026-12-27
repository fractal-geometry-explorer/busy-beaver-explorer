"""Visit rules of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- (24 December 2026), checked against direct simulation.

usage: python3 holdouts/MACHINE/py/visit_rules.py [STEPS] [--start A|B|E]      (from the repository root; default 1e9)

Words: x = 011, y = 101, M = 01010110110.  A *visit* is a moment when the head, in state C, stands on a new blank
cell at the left end.  The tape at a visit is the bit string from that cell to the last 1.

The rule table (observed: every rule is compared with the run, none is proved):
  every visit removes one x at the far left and applies one local rewrite at the *first front*: the first place
  after a prefix (x* M)* x^c that is not an x or an M.
      B   x^c 1...          ->  x^(c+2) 0...     the 1 is flipped (the front reads 101, 1101, 10011 or a last 1)
      A   x^c 001           ->  x^(c+3)
      G   x^c 0 101101      ->  x^(c+4) 0
      K   x^c 0001          ->  x^(c+2) 0101
      F1  x^c 010 011       ->  x^(c+1) 010 101101
      F2  x^c 010 101101 x^7 -> x^c M 1 y^8
      R1  x^c (end)         ->  x^(c+2) 01
      R2  x^c 01 (end)      ->  x^(c+1) 010 101101
      R3  x^c 010 101101 (end) -> x^c M 1 y^4
  S   when no x is left at the far left (the tape starts 0 M x^n M): M becomes x^2 0 and two front steps are made
      beyond the block x^n.
So a block of unconverted material, read as y words, is eaten one word per two visits (B then A), and each word
gives 5 x.  When the front is in the first block the same two rules are the "load" of the README (2 of the 5 x
are the ones the two visits remove, so the block gains 3).  step() returns None when no rule applies.

`--start B` and `--start E` run the same table started in another state; those runs are the mirror images of the
runs of 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA--- and 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---.

Measured (3e9 steps): start A 42,996 of 43,001 visits follow the table; start B 38,734 of 38,739; start E 45,855
of 45,856.  No rule ever predicts a wrong tape.  The visits without a rule are the first few of each run and rare
events where a block shorter than 8 meets a front (printed at the end).
"""
import os
import subprocess
import sys
M='01010110110';T='010110110'
def runlen(s,i,w):
    k=0
    while s.startswith(w,i+3*k): k+=1
    return k
def front(s,i=0):
    """Skip (x* M)* x* from i.  Returns (p, c): the position of the first front and the x count just before it."""
    while True:
        c=runlen(s,i,'011'); i+=3*c
        if s.startswith(M,i): i+=11
        else: return i,c
def fstep(s,start=0):
    """One front step on s[start:]: a local rewrite at the first front.  Returns (name, new string) or None."""
    p,c=front(s,start)
    pre=s[:p-3*c]; r=s[p:].rstrip('0')
    x=lambda k:'011'*k
    if c or s.endswith(M,0,p):
        if r=='1' or r.startswith('1101') or r.startswith('10011'):
                                  return 'B',  pre+x(c+2)+'0'+r[1:]             # 1 -> 0 (before y, before 0x, or last)
    if c:
        if r=='':                 return 'R1', pre+x(c+2)+'01'                  # right end: x^c -> x^(c+2) 01
        if r=='01':               return 'R2', pre+x(c+1)+'010101101'           # x^c 01 -> x^(c+1) 010 y^2
        if r=='010101101':        return 'R3', pre+x(c)+M+'1101101101101'       # x^c 010 y^2 -> x^c M 1 y^4
        if r.startswith('101'):   return 'B',  pre+x(c+2)+'001'+r[3:]           # x^c 101 -> x^(c+2) 001
        if r.startswith('0001'):  return 'K',  pre+x(c+2)+'0101'+r[4:]          # x^c 0001 -> x^(c+2) 0101
        if r.startswith('001'):   return 'A',  pre+x(c+3)+r[3:]                 # x^c 001 -> x^(c+3)
        if r.startswith('0101101'): return 'G', pre+x(c+4)+'0'+r[7:]            # x^c 0 y^2 -> x^(c+4) 0
        if r.startswith('010011'):  return 'F1', pre+x(c+1)+'010101101'+r[6:]   # x^c 010 x -> x^(c+1) 010 y^2
        if r.startswith('010101101'+x(7)): return 'F2', pre+x(c)+M+'1'+'101'*8+r[30:]   # 010 y^2 x^7 -> M 1 y^8
        return None
    return None
def step(s):
    assert s[0]=='0'
    if s.startswith(M,1):                                # S: the budget is empty: M x^n M -> x^2 0 x^n M, two front steps beyond
        n=runlen(s,12,'011')
        if not (n and s.startswith(M,12+3*n)): return None
        s2='0'+'011'*2+'0'+s[12:]
        st=8+3*n+11; names=''
        for _ in range(2):
            r=fstep(s2,st)
            if r is None: return None
            names+=r[0]; s2=r[1]
        return 'S+'+names, s2
    if not s.startswith('011',1): return None
    r=fstep(s,1)
    if r is None: return None
    if not r[1].startswith('0011'): return None
    return r[0],'0'+r[1][4:]                             # one x leaves the far left
def main(argv):
    steps = argv[0] if argv and not argv[0].startswith("-") else "1e9"
    start = argv[argv.index("--start") + 1] if "--start" in argv else "A"
    here = os.path.dirname(os.path.abspath(__file__))
    exe = "/tmp/visit_snap"
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(here, "snap.c")], check=True)
    p = subprocess.Popen([exe, "1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---", steps, start, "C", "L"],
                         stdout=subprocess.PIPE, text=True)
    from collections import Counter
    cnt = Counter()
    prev = None
    bad = []
    n = 0
    for line in p.stdout:
        if line.startswith("HALT"):
            print(line.strip())
            break
        t, s = line.split()
        s = s.rstrip("0")
        if prev is not None:
            n += 1
            r = step(prev[1])
            if r is None:
                cnt["no rule"] += 1
                bad.append(prev[0])
            elif r[1].rstrip("0") == s:
                cnt[r[0]] += 1
            else:
                cnt["WRONG " + r[0]] += 1
                bad.append(prev[0])
        prev = (t, s)
    print(f"start {start}, {steps} steps: {n} visits, {n - len(bad)} follow the table")
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]):
        print(f"  {k:10} {v}")
    print("visits without a rule begin at steps:", ", ".join(bad[:40]))
    return 1 if any(k.startswith("WRONG") for k in cnt) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
