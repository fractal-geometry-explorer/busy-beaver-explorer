from loc2 import run2, W, tok
import sys
def show(ts):
    r=''.join(W(t) for t in ts); st,out,mx=run2(r)
    o=(out[1:] if st=='B' else out).rstrip('0'); i=r.rstrip('0')
    o3=o; # compare: input as seen from cell 0 is '0100'+r ; output o starts at cell 1 (B) or 0 (C)
    full_in='0100'+i; full_out=(('1' if st=='B' else '')+o)
    k=0
    while k<min(len(full_in),len(full_out)) and full_in[-1-k]==full_out[-1-k]: k+=1
    print(' '.join(ts), st, 'in ', full_in); print(' '*len(' '.join(ts)), st, 'out', full_out, ' common suffix bits', k, 'of', len(full_in), 'maxpos', mx)
if __name__ == "__main__":
  for n in range(0,9): show(['D2','10','D%d'%n,'D0','D1','D2','10','D3'])
