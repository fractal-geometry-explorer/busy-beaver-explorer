from spec import *
import sys
which=sys.argv[1]
if which=='cq':
  for wa1 in (5,9,13):
    for v0 in (2,6):
        walk(Cq('n+2',wa1,enc(v0,'m+12','F')),3)
if which=='pair':
  for M in (0,4):
    for r in range(3):
      rv=' '.join(['1 0 0']*r)
      walk(cfg0(f"{W('x+2')} 1 1 1 0 0 {rv} "+B(10,M,B('v+2','m+12','R'))),4)
