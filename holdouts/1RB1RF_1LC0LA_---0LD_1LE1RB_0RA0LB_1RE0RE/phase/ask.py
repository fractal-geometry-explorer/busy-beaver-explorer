import subprocess
def ask(S):
    return subprocess.run(['./tail','phase'],input='\n'.join(S)+'\n',capture_output=True,text=True).stdout.splitlines()
def show(S):
    for s,o in zip(S,ask(S)):print(f'{s:55s} -> {o}')
if __name__=='__main__':
    H=10**6*3
    for r in (0,1,2):
        print('interior b, type',r)
        show([f'A{H+r} B5 x1 A1000 B{b} x1 A300 B5 x1 A100 B5 x1 A40 B2' for b in (0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,34,35,36,37)])
        show([f'A{H+r} B5 x1 A1001 B{b} x1 A300 B5 x1 A100 B5 x1 A40 B2' for b in (34,35,36,37)])
    for r in (0,1,2):
        print('head b, type',r)
        show([f'A{3000+r} B{b} x1 A300 B5 x1 A100 B5 x1 A40 B2' for b in (4,5,6,7,8,9,10,11,34,35,36,37)])
