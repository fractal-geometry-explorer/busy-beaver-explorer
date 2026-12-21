import pickle,difflib,collections,sys
from ttok import shape
trans=pickle.load(open(sys.argv[1],'rb'))
def fmt(x):
    if x[0]=='D': return f'D{x[1]}'
    if x[0]=='O': return f'1^{x[1]}'
    if x[0]=='T': return f'(10)^{x[1]}'
    return x[1]
kinds=collections.Counter(); ex={}
for (s0,s1,a,b) in trans:
    sa=shape(a); sb=shape(b)
    sm=difflib.SequenceMatcher(a=sa,b=sb,autojunk=False)
    for op,i1,i2,j1,j2 in sm.get_opcodes():
        if op=='equal': continue
        # position from the left (index) and from the right
        key=(tuple(fmt(x) if x[0]=='L' else x[0] for x in a[i1:i2]), tuple(fmt(x) if x[0]=='L' else x[0] for x in b[j1:j2]))
        kinds[key]+=1
        if key not in ex: ex[key]=(s0,i1,len(a),[fmt(x) for x in a[max(0,i1-2):i2+2]],[fmt(x) for x in b[max(0,j1-2):j2+2]])
print(len(kinds),'kinds of change')
for k,v in kinds.most_common(int(sys.argv[2])):
    e=ex[k]; print(v, 'at token',e[1],'of',e[2],'step',e[0]); print('    ',' '.join(e[3]),'\n  ->',' '.join(e[4]))
