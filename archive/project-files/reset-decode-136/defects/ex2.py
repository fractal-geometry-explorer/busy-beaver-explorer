import subprocess,sys
TM='1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA'
l=open('s0.txt').read().split(); s=l[3]; h=s.index('|')
pre=s[:h+1]+'1001'
rest=s[h+5:].rstrip('0')
runs=rest.split('0'); print([len(r) for r in runs])
a0,b0=len(runs[0]),len(runs[1])
def run(t,steps=200000):
    open('mod.txt','w').write(' '.join(l[:3])+' '+t+'0'*80+'\n')
    o=subprocess.run(['./tr',TM,'mod.txt',str(steps)],capture_output=True,text=True).stdout
    return 'H' if 'HALT' in o else '.'
for da in range(-3,4):
    print('a%+d'%da, ' '.join(run(pre+'1'*(a0+da)+'0'+'1'*(b0+db)+'0'+'0'.join(runs[2:]),3000) for db in range(-3,4)))
import re
def endw(t,steps=3000):
    open('mod.txt','w').write(' '.join(l[:3])+' '+t+'0'*80+'\n')
    o=subprocess.run(['./tr',TM,'mod.txt',str(steps)],capture_output=True,text=True).stdout
    if 'HALT' in o: return 'H'
    e=o.split('END')[1].split(); tt=e[3].replace('|','').rstrip('0')
    return tt[-24:]
print()
for da in range(-2,3):
    print('a%+d'%da, ' '.join(endw(pre+'1'*(a0+da)+'0'+'1'*(b0+db)+'0'+'0'.join(runs[2:]))[-30:] for db in range(-2,3)))
