import pickle,collections,sys
from tm import step
sys.path.insert(0,'.')
exec(open('path.py').read().split("print(len(path))")[0])
word=[r for T,r in path]
# steer: find A>=5 such that orbit from (A,[]) follows the word
def follow(A):
    M,T=A,()
    for i,r in enumerate(word):
        if (M-5)%3!=r: return i
        s=step(M,T)
        if s=='H': return ('H',i)
        M,T=s
    return len(word)
# digit-by-digit: A = 5 + sum
A=5; c=1
for i in range(len(word)+1):
    f=follow(A)
    if isinstance(f,tuple): print('halt at',f,'A=',A); break
    # adjust by multiples of 3^f
    for d in (1,2):
        A2=A+d*3**f
        f2=follow(A2)
        if isinstance(f2,tuple) or f2>f: A=A2;break
print(A, A.bit_length())
