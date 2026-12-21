from absrle import oracle, fmtI
from tparse import parse_tokens
st=([(1,1,50),(1,4,4),(0,0,1),(1,3,7),'M',(0,5,6),(0,17,19),(1,4,14)],16,1)
for j in range(400):
    res=oracle(*st)
    if res=='HALT': print('HALT at sweep',j,fmtI(*st)[:200]); break
    p=parse_tokens(res)
    if p is None: print('noparse',j); break
    if j<6 or j%50==0: print(j,fmtI(*p)[:160])
    st=p
