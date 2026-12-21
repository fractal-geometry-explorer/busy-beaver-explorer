import sys, random
P='/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py'
sys.path.insert(0,P)
src=open(P+'/round_check.py').read().split('real = int')[0]
src=src.replace("if J < 2 * n + 5: return ('small', c, J)","if J < 2 * n + 5: SM.append(J); return ('small', c, J)")
SM=[]; M={'SM':SM}; exec(src,M)
random.seed(2); st={}
for t in range(300):
    I=random.randint(0,20); g1=10418+2*I+random.choice([0,0,2*random.randint(1,300)])
    W=M['norm']([[0,g1],[1,6],[0,random.choice([random.randint(7,60),random.randint(7,3000),random.randint(7,40000)])],[1,6],[0,random.randint(7,3000)],[1,6]])
    SM.clear()
    try: M['predict'](W); continue
    except Exception as e: k=(str(e), tuple(SM))
    st[k]=st.get(k,0)+1
for k,v in sorted(st.items(),key=str): print(k,v)
