import sys
sys.path.insert(0,'/tmp/col')
exec(open('eread.py').read().split('from collections')[0])
for D in ['1011','10001011']:
    t=[int(c) for c in '0110'*4+'110001000101'+D+'1001'*5+'1']+[0]*40
    for j in range(10):
        mx=esend(t); s=''.join(map(str,t[16:16+4*12]))
        print(j+1,' '.join(s[i:i+4] for i in range(0,len(s),4)),'maxword',(mx-16)//4)
