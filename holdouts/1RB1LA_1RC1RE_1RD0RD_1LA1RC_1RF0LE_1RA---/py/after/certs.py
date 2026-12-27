"""Writes programs, markers and strings as Lean terms, for long_strings.py and erased_runs.py."""
import textwrap
marks={};inks={};mdef=[];idef=[]
def bs(s): return f"bs {len(s)} {hex(int(s[::-1],2))}" if s else "[]"
def op(o):
    if o[0]=='g': return f".go {o[1]} {o[2]}"
    if o[0]=='l':
        k=tuple(o[2:])
        if k not in marks: marks[k]=f"ml{len(marks)}"; mdef.append(f"def {marks[k]} : Mark := ⟨{', '.join(map(bs,k))}⟩")
        return f".lev {o[1]} {marks[k]}"
    if o[2] not in inks: inks[o[2]]=f"il{len(inks)}"; idef.append(f"def {inks[o[2]]} : List Bool := {bs(o[2])}")
    return f".ink {o[1]} {inks[o[2]]}"
def prog(p):
    parts=[];cur=[];i=0
    while i<len(p):
        j=i
        while j<len(p) and p[j]==['g',[],0]: j+=1
        if j-i>=3:
            if cur: parts.append("["+", ".join(cur)+"]"); cur=[]
            parts.append(f"gs {j-i}"); i=j
        else: cur.append(op(p[i])); i+=1
    if cur: parts.append("["+", ".join(cur)+"]")
    if not parts: return "[]"
    if len(parts)==1: return parts[0] if parts[0][0]=='[' else f"({parts[0]})"
    return "(List.flatten ["+", ".join(parts)+"])"
def wrap(s): return "\n".join(textwrap.wrap(s,170,subsequent_indent="    ",break_long_words=False,break_on_hyphens=False))
