import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
m=Mac()
for it in range(16):
    r=m.find() if m.mode[0]=='mac' else None
    q,l,rr=m.tape()
    print(it,m.mode,r,'ABCDEF'[q],''.join(map(str,l)),'|',''.join(map(str,rr)))
    m.step()
