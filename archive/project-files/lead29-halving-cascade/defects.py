import sys
# read sim lines "t st headoff tape"; print defect form: gaps between doubled bits, with bit letter (a=00,b=11)
for line in sys.stdin:
    p=line.split()
    if len(p)<4: print(line.strip()); continue
    t,st,h,tp=p
    out=[];last=0
    for i in range(len(tp)-1):
        if tp[i]==tp[i+1]:
            out.append(f"{i-last}{'ab'[int(tp[i])]}"); last=i+1
    out.append(f"{len(tp)-1-last}|")
    print(t,st,h,' '.join(out))
