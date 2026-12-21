import sys,re
src,dst,ns,tnf=sys.argv[1:5]
s=open(src).read()
s=s.replace('H64715',ns).replace('1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---',tnf)
n0=s.count('obtain ⟨y1, y2, u1, ub, u2, u3⟩')
s=s.replace('obtain ⟨y1, y2, u1, ub, u2, u3⟩','obtain ⟨y1, y2, u1, u2, u3⟩')
s=re.sub(r'(have s1 : steps 1 ⟨cons false L, cons true y1, \.E⟩ = some ⟨cons false \(cons false L\), y1, )\.E⟩ := rfl\n(\s*)obtain ⟨t2, c2⟩ := ub false \(cons false L\)\n\s*have s2 : [^\n]*\n',
         r'\1.A⟩ := rfl\n',s)
s=s.replace('(steps_seq trans s1 (steps_seq trans c2\n          (steps_seq trans s2 (steps_seq trans c3','(steps_seq trans s1\n          (steps_seq trans c3')
s=s.replace('exact ud_d (q_bounce_open _ n0 X) (q_inc_open','exact ud_d (q_inc_open')
s=s.replace('The five left rows','(Ported 9 December 2026 to this E1 = 0RA sibling: a unit has no bounce in E before its first increment.)\nThe five left rows',1)
assert n0==2, n0
open(dst,'w').write(s)
