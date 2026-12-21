import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
def carry_exc(s):
    """from SC([(0,0)]+s) (level1 = (2,M) preceded by empty) run one excursion"""
    st,cur=S.plain_next([(0,0)]+s,10**7)
    return cur
if __name__=='__main__':
    M=40
    for c1 in range(0,8):
      for low in ([],[(0,6)],[(0,9)],[(3,6)],[(4,6)],[(5,9)],[(2,6)],[(2,7)],[(2,9)]):
        s=[(2,M),(2,c1)]+low
        r=carry_exc(s); p=S.phi([(2,M+2)]+s[1:])
        print(c1,low,'->',r,' phi:',p)
