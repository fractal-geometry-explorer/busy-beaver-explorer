from ret import T, D, tok
import sys
def W(t): return '10' if t=='10' else D(int(t[1:]))
n=int(sys.argv[1]); rest=[x for x in sys.argv[2].split(',') if x]
pre='0100'+D(2)+'10'; c0=len(pre)+len(D(n))
tape=list(map(int,pre+D(n)+''.join(W(t) for t in rest)))+[0]*3000; pos=0; q=0; step=0
while pos>=0:
    b=tape[pos]; t=T[(q,b)]
    if pos==c0-1 and t[1]==1:
        R=''.join(map(str,tape[c0:])).rstrip('0')
        print('%5d'%step,'ABCDEF'[t[2]], 'left-of-c0:', ''.join(map(str,tape[len(pre)-2:c0])), '| R:', ' '.join(tok(R)))
    tape[pos]=t[0]; pos+=t[1]; q=t[2]; step+=1
