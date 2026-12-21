from load import *
def C(x):
    m,s=x
    if s==END: return '$'
    if s==3:
        if m%2: return '1' if m==1 else ('o1' if m%4==1 else 'o3')
        return 'e2' if m%4==2 else 'e0'
    return f"{m}_{s}" if m<=3 else (('O' if m%2 else 'E')+f"_{s}")
def word(t): return [C(x) for x in t]
END_K=4
