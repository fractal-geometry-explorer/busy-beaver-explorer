# read simr output, print lines where the shape (tokens with exponents blanked) changes, with the line before
import sys,re
prev=None;prevshape=None
for line in sys.stdin:
    if '|' not in line: print(line.strip()); continue
    t,tape=line.split('|',1)
    sh=re.sub(r'\^\d+','^',tape)
    if sh!=prevshape:
        if prev: print('  ',prev.strip())
        print('->',line.strip())
    prevshape=sh;prev=line
