import subprocess
def cfgat(m, n):
    """(state index, left cells far->near, right cells far->near incl head cell) at step n, via ./at"""
    out = subprocess.run(['/tmp/w/at', m, str(n)], capture_output=True, text=True).stdout.split()
    st = ord(out[0]) - 65; off = int(out[1]); tp = out[2] if len(out) > 2 else ''
    # off = head position minus index of leftmost nonzero cell
    if off < 0: tp = '0' * (-off) + tp; off = 0
    if off >= len(tp): tp = tp + '0' * (off - len(tp) + 1)
    left = [int(c) for c in tp[:off]]
    right = [int(c) for c in tp[off:]][::-1]
    return st, left, right
