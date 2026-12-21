import sys,re
prev=None;prevshape=None
filt=sys.argv[1] if len(sys.argv)>1 else None
for line in sys.stdin:
    if '|' not in line: print(line.strip()); continue
    if filt and not re.search(filt,line): continue
    t,tape=line.split('|',1)
    sh=re.sub(r'\^\d+','^',tape); sh=re.sub(r'\b[01]0 \(','M (',sh)
    if sh!=prevshape:
        if prev: print('  ',prev.strip())
        print('->',line.strip())
    prevshape=sh;prev=line
