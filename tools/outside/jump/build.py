"""Build the jump finder for one machine.

usage: python3 tools/outside/jump/build.py MACHINE [PROGRAM]     (default program: ./jump-MACHINE)

Lean compiles the machine's outside/dm_map.lean to C. The functions that DeepMind's step function needs are taken out of
that C file and compiled against rt.h instead of Lean's own runtime, then linked with jump.cpp.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from dm_extract import LEAN, folder  # noqa: E402

FUNC = re.compile(r"^(?:LEAN_EXPORT |static |inline )*(?:lean_object\*|uint8_t|uint32_t|size_t|uint64_t) (\w+)\([^;{\n]*\)\{$", re.M)
CACHE = os.path.join(tempfile.gettempdir(), "dm-jump")


def root_is_list(lean):
    """is the state a type with a single constructor around a single list? Lean stores it as the list itself"""
    for m in re.finditer(r"^inductive (\w+)[^\n]*where\n((?:[ \t]+[^\n]*\n|[ \t]*\n)+)", lean, re.M):
        cs = [x for x in m[2].split("\n") if x.strip().startswith("|")]
        if len(cs) == 1 and re.fullmatch(r"\| \w+ \(\w+ : List [^()]*\)", cs[0].strip()) and re.search(r"^def \w*[sS]tart\w* : " + m[1] + r"\b", lean, re.M):
            return True
    return False


def extract(text, lean):
    """the C text of dmStart and dmStep with everything they call"""
    ms = list(FUNC.finditer(text))
    end = text.index("initialize_Init(", ms[-1].start())
    funcs = {m[1]: text[m.start():n] for m, n in zip(ms, [m.start() for m in ms[1:]] + [end])}
    funcs = {k: v[:v.rindex("\n}") + 3] for k, v in funcs.items()}
    data = {}
    for m in re.finditer(r"^(?:static |LEAN_EXPORT )*(?:const )?(?:lean_\w+|uint8_t)\*? (\w+)(?: = .*)?;$", text, re.M):
        if not m[0].startswith("LEAN_EXPORT") or "=" in m[0]:
            data[m[1]] = m[0]
        else:
            data.setdefault(m[1], m[0])
    protos = {m[1]: m[0] for m in re.finditer(r"^(?:LEAN_EXPORT |static )*(?:lean_object\*|uint8_t) (\w+)\(.*\);$", text, re.M)}
    seen, order, todo = set(), [], ["l_dmStep", "l_dmStart"]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        order.append(x)
        body = funcs.get(x, "") + data.get(x, "")
        if x in data and "_init_" + x in funcs:
            body += " _init_" + x
        todo += [y for y in set(re.findall(r"\b\w+\b", body)) if y in funcs or y in data]
    inits = [m[0] for m in re.finditer(r"^(\w+) = _init_\1\(\);$|^(\w+) = lean_unbox\(_init_\2\(\)\);$", text, re.M) if (m[1] or m[2]) in seen]
    fs = [x for x in order if x in funcs]
    # data in the order of the file: an object is defined before the objects that point to it
    ds = sorted((x for x in order if x in data), key=lambda x: text.index(data[x]))
    out = ['#include "rt.h"']
    out += [(protos.get(x) or funcs[x].split("{\n", 1)[0] + ";").replace("LEAN_EXPORT ", "static ") for x in fs]
    out += [data[x].replace("LEAN_EXPORT ", "static ") for x in ds]
    out += [funcs[x].replace("LEAN_EXPORT ", "static ", 1) for x in fs]
    out += ["void dm_init() {"] + inits + ["}"]
    start = "l_dmStart()" if "l_dmStart" in funcs else "(lean_object*)l_dmStart"
    out += [f"O dm_start() {{ return {start}; }}", "O dm_step(O s) { return l_dmStep(s); }",
            f"extern const bool dm_root_list = {'true' if root_is_list(lean) else 'false'};", ""]
    return "\n".join(out)


def engine():
    """jump.cpp compiled, once per version of its source"""
    os.makedirs(CACHE, exist_ok=True)
    src = [os.path.join(HERE, f) for f in ("jump.cpp", "rt.h")]
    o = os.path.join(CACHE, "jump.o")
    if not os.path.exists(o) or os.path.getmtime(o) < max(map(os.path.getmtime, src)):
        subprocess.run(["g++", "-std=c++20", "-O2", "-w", "-c", "-o", o + ".tmp%d" % os.getpid(), src[0]], check=True)
        os.replace(o + ".tmp%d" % os.getpid(), o)
    return o


def compile_lean(machine, d):
    """write m.lean (the step function without decoding and printing) and m.c into folder d; returns the C text"""
    with open(os.path.join(folder(machine), "outside", "dm_map.lean")) as f:
        lean = f.read()
    lean = lean[:lean.index("-- ---- running it")]
    lean = lean[:re.search(r"^(partial )?def dmStr\b", lean, re.M).start()]
    with open(os.path.join(d, "m.lean"), "w") as f:
        f.write(lean)
    subprocess.run([LEAN, "-c", "m.c", "m.lean"], cwd=d, check=True, capture_output=True, timeout=600)
    with open(os.path.join(d, "m.c")) as f:
        return f.read()


def build(machine, exe):
    obj = engine()
    with tempfile.TemporaryDirectory() as d:
        text = compile_lean(machine, d)
        with open(os.path.join(d, "m.lean")) as f, open(os.path.join(d, "m.cpp"), "w") as g:
            g.write(extract(text, f.read()))
        subprocess.run(["g++", "-std=c++20", "-O2", "-w", "-fpermissive", "-I", HERE, "-o", exe + ".tmp", os.path.join(d, "m.cpp"), obj, "-lgmp"],
                       check=True, timeout=600)
        shutil.move(exe + ".tmp", exe)


if __name__ == "__main__":
    build(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "./jump-" + sys.argv[1])
