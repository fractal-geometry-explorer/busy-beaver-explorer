"""tokh.py: lines 'step pos state bits-with-|' -> tokens with the head shown as [S]."""
import sys
from tok import toks
for line in sys.stdin:
    p=line.split()
    if len(p)<4: print(line.strip()); continue
    l,r=p[3].split('|')
    print(p[0], toks(l), f"[{p[2]}]", toks(r))
