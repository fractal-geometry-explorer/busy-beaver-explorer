import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/py')
from classround import table, round_s
M={'A':'1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA','B':'1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE','C':'1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB'}
T={k:table(v) for k,v in M.items()}
def blocks(s):
    lead = s.startswith('0')
    return ('0+' if lead else '')+str([len(x) for x in s.lstrip('0').split('0')]) if '00' not in s.strip('0') else s
def rnd(m,bl,lead=''):
    st=lead+'0'.join('1'*b for b in bl)
    n,out=round_s(T[m],st,10**7)
    return n,out
if __name__=='__main__':
    m=sys.argv[1]; bl=list(map(int,sys.argv[2:]))
    n,out=rnd(m,bl); print(n, blocks(out) if out not in('HALT','TIMEOUT') else out)
