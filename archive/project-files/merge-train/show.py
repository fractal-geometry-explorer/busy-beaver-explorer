import sys,re
for p in sys.argv[1:]:
    s=open(p).read()
    for i,m in enumerate(re.finditer(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',s,re.S)):
        print('#####',p.split('/')[1][:30],'hunk',i); print('--- MAIN:'); print(m.group(1)); print('--- PATCH:'); print(m.group(2))
