import sys; sys.path.insert(0,'/home/user/work/port'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import vis14, closed
def enc(t): return ''.join('100' if c=='1' else '000' for c in t)
def show(low, b, B=40, a=1):
    N=(0b1001<<B)|low; n=N.bit_length()-1; top=bin(N)[2:]; E=enc(top)
    print('N low', bin(low), 'b',b,'eat', closed.eat(b,N)[:3] if a else 'copy')
    for x in vis14.trace(N,n,a,b,lim=10**6):
        if x[0]=='phase': print('   phase w=%d u=%d k=%d'%x[1:]); continue
        if x[0] in('END','HALT'): print('  ',x); break
        L=x[1]; w=0
        while 3*(w+1)<=len(L) and L[3*w:3*w+3]==E[3*w:3*w+3]: w+=1
        print('   %s lenV=%d D=%d  kept=%d tail=%s  R=%s'%(x[0],x[2],x[3],w,L[3*w:][:60],x[4][:6]))
if __name__=='__main__':
    for s in sys.argv[2:]: show(int(s,2), int(sys.argv[1]))
