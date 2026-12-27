import os,sys,subprocess,re
HERE=os.path.dirname(os.path.abspath(__file__))
TRIO=os.path.join(HERE,'../../../../tools/trio/trio')
sys.path.insert(0,os.path.join(HERE,'../../../../tools/trio'))
import fill
line=open(sys.argv[1]).read().split('\n')
l=[x for x in line if x.startswith('w 152 A done')][0]
rp=l.split('right part ')[1].strip()
m=re.match(r'(\S+) \(0110\)\^99 (\S+) (\(0110\)\^\d+ 011)',rp)
head,ctr,rest=m[1],m[2],m[3]
o=subprocess.run([TRIO,'from','152E','5',f"{head} (0110)^99 1100110111 {rest}"],capture_output=True,text=True).stdout
l157=[x for x in o.split('\n') if x.startswith('w 157 A done')][0]
rp=l157.split('right part ')[1].strip(); print(re.sub(r'\d{30,}','BIG',rp))
for t in ('0011','0001','0111'):
    tape=rp.replace(' 0011011011 ',' '+t+'011011 ')
    assert tape!=rp or t=='0011'
    o=subprocess.run([TRIO,'from','157E','4',tape],capture_output=True,text=True,timeout=100).stdout
    print('== t =',t)
    for x in o.split('\n'):
        if x.strip(): print('  ',re.sub(r'\d{30,}','BIG',x)[:260])
