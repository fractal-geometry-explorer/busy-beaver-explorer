from load import *
import random,sys
M=FastModel(MACHINES[0])
random.seed(int(sys.argv[1])); t=((2,END),)
def sk(t):
    out=[]
    for x in t:
        if regular(x):
            if x==(1,3): out.append('.')
            else: out.append('o' if x[0]%4==1 else 'q')
        else: out.append('['+fmt((x,))+']')
    return ''.join(out)
for r in range(int(sys.argv[2])):
    U=M.G(t); y=random.randrange(2); t=split(U,y)
    if r>=int(sys.argv[3]): print(r,y,sk(t))
