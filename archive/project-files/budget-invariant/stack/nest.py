import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
def until_cov(s, maxev=2000):
    """plain events from s until a stack where phi is defined and level 1 is big again; return list of stacks"""
    cur=s; out=[]
    for _ in range(maxev):
        st,cur=S.plain_next(cur,10**7)
        if not isinstance(cur,list): return out+[cur]
        cur=[x for x in cur]
        out.append(cur)
        if cur[0]!=(0,0) and cur[0][0]>=30: return out
    return out+['MAX']
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 40
    for c in range(0,6):
        for low in ([],[(3,6)],[(4,6)],[(5,6)],[(0,6)],[(0,9)],[(2,6)],[(2,9)],[(2,6),(4,6)],[(4,9)],[(6,6)]):
            r=until_cov([(2,N),(2,c)]+low)
            print(c,low,'->',r[-1], len(r))
