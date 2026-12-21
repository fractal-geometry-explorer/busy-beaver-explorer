import itertools,functools,sys
from comp import analyse
TOK={'a':'10','t0':'1000','t1':'1100','t2':'0100'}
T='0000100'
@functools.lru_cache(None)
def H(X):
    w=T+'1100'+'0'+''.join(TOK[x] for x in X)+'0'
    return analyse(w,400000)
