from functools import lru_cache
WALLS=['1001100','100110','10011','10010','1001','0']
def parse(s):
    s=s.rstrip('R')
    @lru_cache(None)
    def f(i, need_run):
        # returns list of tokens or None; runs first
        if i==len(s): return []
        if s.startswith('1000',i):
            r=f(i+4, False)
            if r is not None:
                if r and isinstance(r[0],int): return [r[0]+1]+r[1:]
                return [1]+r
        if not need_run:
            for w in WALLS:
                if s.startswith(w,i):
                    r=f(i+len(w), True)
                    if r is not None and (r==[] or isinstance(r[0],int)): return [w]+r
        return None
    return f(0, True)
