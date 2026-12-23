#!/usr/bin/env python3
"""The counting rule for the remains (hyb.rem_rule) against the plain simulation p3rem.c, for every n up to 300 and a few
larger n. Build first: gcc -O2 -o p3rem p3rem.c. Also runs the rule to 1,000,000 digits to see that no other shape occurs."""
import sys,hyb
ns=list(range(1,301))+[1000,3001,12000]+[int(a) for a in sys.argv[1:]]
bad=0
for n in ns:
    if hyb.rem_rule(n)!=hyb.rem_sim(n): bad+=1; print('MISMATCH',n)
st=[1,1,[3,7],[2]]; mx=0
for n in range(1,1000000): st=hyb.rem_step(st); mx=max(mx,len(st[2]))
print(len(ns),'cases',('ALL MATCH' if not bad else '%d MISMATCH'%bad),'; rule runs to 1,000,000 digits, longest tail',mx,'runs')
