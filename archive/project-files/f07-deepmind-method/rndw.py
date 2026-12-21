import sys, random, subprocess
sys.path.insert(0,'/tmp/claude-0/ts')
import wsim as tsim2
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); ns=int(sys.argv[3])
bad=0; stats={}
for t in range(n):
    rows=[]
    for q in range(ns):
        row=""
        for b in range(2):
            if (q,b)==(0,0): row+="1RB"; continue
            if random.random()<0.08: row+="---"
            else: row+=random.choice("01")+random.choice("LR")+random.choice("ABCDEF"[:ns])
        rows.append(row)
    m="_".join(rows)
    out=subprocess.run(['/tmp/claude-0/ts/test/direct',m,'3000000'],capture_output=True,text=True).stdout.split()
    for K in (0,):
        s=tsim2.Sim(m)
        s.run(max_events=200000)
        key=(out[0], 'H' if s.halted else ('N' if s.nonhalt else '?'))
        stats[key]=stats.get(key,0)+1
        if out[0]=='halt':
            if s.halted:
                if s.ones()!=int(out[2]) or (s.exact and s.steps!=int(out[1])): bad+=1; print("MISMATCH",m,K,out,s.ones(),s.steps,s.exact)
            elif s.nonhalt: bad+=1; print("FALSE NONHALT",m,K,out,s.nonhalt)
        elif out[0]=='run' and s.halted and s.exact and s.steps<=3000000: bad+=1; print("FALSE HALT",m,K,s.steps)
print("bad",bad,stats)
