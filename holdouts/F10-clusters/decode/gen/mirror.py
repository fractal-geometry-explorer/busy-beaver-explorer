import sys
def mirror(m): return '_'.join(''.join((t if t[0]=='-' else t[0]+('L' if t[1]=='R' else 'R')+t[2]) for t in (s[:3],s[3:])) for s in m.split('_'))
if __name__=="__main__": print(mirror(sys.argv[1]))
