import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import show_items
s=msim.Sim(); orig=msim.match_unit_tail
T=int(sys.argv[2])
def spy(li,t1):
    m=orig(li,t1)
    if m and t1 and m[2]==0 and m[1]==T:
        L,R=msim.norm(s.c); print(show_items(L[-int(sys.argv[3]):]))
    return m
msim.match_unit_tail=spy
msim.run(s,until_steps=float(sys.argv[1]))
