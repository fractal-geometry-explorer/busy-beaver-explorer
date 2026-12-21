# compare psim bounce map (no jumps) with dec output lines (C-bounces)
import sys
from psim import bounce
lines=[l for l in open('d3e8.txt') if ':' in l]
def parse(l): return [x[1:] if x[0]=='.' else int(x) for x in l.split(':')[1].split()]
toks=parse(lines[0]); bad=0
for i in range(1,len(lines)):
    out,_,_=bounce(toks)
    if out!=parse(lines[i]): bad+=1; print('MISMATCH at',i); print(toks); print(out); print(parse(lines[i])); break
    toks=out
print('checked',i,'bad',bad)
