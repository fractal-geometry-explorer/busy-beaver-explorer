import sys, re
sys.path.insert(0,'/home/user/work')
from closure import *
def parse_items(s):
    out=[]
    for t in s.split():
        if t=='$': out.append('$'); continue
        m=re.fullmatch(r'\((\d\d)\)\^(\d+)(\+?)',t)
        if m: out.append((m.group(1), ('ge',int(m.group(2))) if m.group(3) else int(m.group(2))))
        else: out.append(('s',t))
    return tuple(out)
def parse_cfg(s):
    m=re.search(r' ([A-F])> ',' '+s+' ')
    L=parse_items(s[:m.start()-1] if m.start()>0 else ''); R=parse_items(s[m.end()-1:])
    return (L,'ABCDEF'.index(m.group(1)),R)
if __name__=='__main__':
    P[0]=3
    S=Search(4,12,9)
    cfg=parse_cfg(sys.argv[1])
    print(show_cfg(*cfg))
    S.cur=cfg
    try: S.process(cfg)
    except Fail as e: print('FAIL',e)
    for c in S.queue: print(' ->', show_cfg(*c))
