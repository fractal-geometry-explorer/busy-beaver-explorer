"""gmc.py: compile a map module (tools/sweep/maps/m_*.py) to bytecode for the C engine gmpmap.c.

The engine does not get a hand-written C port of each map.  It runs the module's own Python functions (`step`,
`accel`, `margin` and the helpers they call), compiled from their source by this file into a small register
bytecode that gmpmap.c executes with GMP integers.  So the C run and engine.py run the same text; what remains to
check is this compiler and the VM, which difftest.py does for every map at once (C against Python, state by state).

Supported Python: int / str / bool / None constants and tuples of them; local variables; + - * // % << >> & | ^,
unary - and not, abs, min, max, bool, int, len, divmod, bl (maps/_common.bl), x.bit_length(); comparisons (chained),
`is None`, `in` / `not in` a constant tuple or dict; and / or / if-else expressions; tuple literals, indexing,
slices with constant bounds; str + str and "fmt" % args (labels); if / while / for v in range(...) / break /
continue / return / pass / assert; tuple assignment; augmented assignment; calls to other top-level functions of
the module (and nested one-line `def`s, lifted with their free variables as extra arguments); module-level constants
(ints, strings, tuples, dicts with constant keys); `raise Stuck(...)`.  `cycle_accel(RULES, s)` (maps/_cycle.py) is
a builtin of the VM.  Anything else is a compile error naming the line.

usage: python3 gmc.py SLUG [OUT.gmb]      (SLUG as in engine.py list, e.g. m_1RB1RB_1LC0RE_ZZZ1LD_0RA1LB_1RA1LF_0LE1LE)
       python3 gmc.py --all OUTDIR       (every module; prints which compile)
"""
import ast
import importlib
import inspect
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SWEEP = os.path.dirname(HERE)
sys.path.insert(0, SWEEP)
sys.set_int_max_str_digits(0)

# opcodes (keep in sync with gmpmap.c)
OPS = """CONST MOV ADD SUB MUL FDIV FMOD SHL SHR AND OR XOR MIN MAX NEG NOT ABS BL BOOL INT LEN
EQ NE LT LE GT GE IS ISNOT JMP JF JT TUP IDX SLICE UNPACK CALL RET STUCK IN FMT CYCLE POW
CJF CJT IDXD IND""".split()
OP = {n: i for i, n in enumerate(OPS)}


class CompileError(Exception):
    pass


class Consts:
    """Constant pool: values are int, str, None, bool, or tuples of constants; dicts are separate."""

    def __init__(self):
        self.vals = []
        self.index = {}
        self.dicts = []

    def key(self, v):
        if isinstance(v, bool) or v is None:
            return ("b", v)
        if isinstance(v, int):
            return ("i", v)
        if isinstance(v, str):
            return ("s", v)
        if isinstance(v, float):
            return ("f", v)
        if isinstance(v, tuple):
            return ("t", tuple(self.key(x) for x in v))
        raise CompileError("unsupported constant %r" % (v,))

    def add(self, v):
        k = self.key(v)
        if k not in self.index:
            if isinstance(v, tuple):
                for x in v:
                    self.add(x)
            self.index[k] = len(self.vals)
            self.vals.append(v)
        return self.index[k]

    def add_dict(self, d):
        items = [(self.add(k), self.add(v)) for k, v in d.items()]
        self.dicts.append(items)
        return len(self.dicts) - 1


class Func:
    def __init__(self, name, params):
        self.name = name
        self.params = list(params)
        self.code = []
        self.locals = {p: i for i, p in enumerate(params)}
        self.nregs = len(params)
        self.ntemp_base = None


class Compiler:
    def __init__(self, mod, slug):
        self.mod = mod
        self.slug = slug
        self.consts = Consts()
        self.funcs = {}          # name -> Func (compiled)
        self.order = []
        self.trees = {}          # name -> (FunctionDef, source module)
        self.lifted = {}         # nested name in a function -> (lifted name, free vars)
        self.dict_ids = {}
        for modobj in (mod,):
            src = inspect.getsource(modobj)
            tree = ast.parse(src)
            for node in tree.body:
                if isinstance(node, ast.FunctionDef):
                    self.trees[node.name] = node

    # ---- globals
    def global_value(self, name):
        if not hasattr(self.mod, name):
            raise CompileError("unknown name %s" % name)
        return getattr(self.mod, name)

    def func_index(self, name):
        if name not in self.funcs:
            if name not in self.trees:
                raise CompileError("unknown function %s" % name)
            self.compile_func(name, self.trees[name])
        return self.order.index(name)

    # ---- function compilation
    def compile_func(self, name, fdef, extra=()):
        a = fdef.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.defaults:
            raise CompileError("%s: only plain positional parameters" % name)
        params = [x.arg for x in a.args] + list(extra)
        f = Func(name, params)
        self.funcs[name] = f
        self.order.append(name)
        # locals: every Name stored anywhere in the body (not nested defs)
        nested = {}
        for st in ast.walk(fdef):
            if isinstance(st, ast.FunctionDef) and st is not fdef:
                nested[st.name] = st
        for node in self._walk_no_nested(fdef):
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store) and node.id not in f.locals:
                f.locals[node.id] = f.nregs
                f.nregs += 1
        f.temp = f.nregs
        f.ntemp0 = f.nregs
        f.maxreg = f.nregs
        f.loops = []
        self.cur = f
        saved_lifted = self.lifted
        self.lifted = dict(saved_lifted)
        for nname, nd in nested.items():
            free = sorted(self._free_vars(nd, f))
            lname = "%s.%s" % (name, nname)
            self.lifted[nname] = (lname, free)
            self.trees[lname] = nd
        for st in fdef.body:
            self.stmt(st)
        # falling off the end returns None
        self.emit("RET", self.konst(None))
        f.nregs = f.maxreg
        for nname, nd in nested.items():
            lname, free = self.lifted[nname]
            if lname not in self.funcs:
                self.lifted_compile(lname, nd, free)
        self.lifted = saved_lifted
        self.cur = None
        return f

    def lifted_compile(self, lname, nd, free):
        saved = self.cur
        self.compile_func(lname, nd, extra=free)
        self.cur = saved

    def _walk_no_nested(self, fdef):
        stack = list(fdef.body)
        while stack:
            n = stack.pop()
            if isinstance(n, ast.FunctionDef):
                continue
            yield n
            stack.extend(ast.iter_child_nodes(n))

    def _free_vars(self, nd, outer):
        params = {x.arg for x in nd.args.args}
        stored = {n.id for n in ast.walk(nd) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        loaded = {n.id for n in ast.walk(nd) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
        return {v for v in loaded - params - stored if v in outer.locals}

    # ---- emission helpers
    def emit(self, op, *args):
        self.cur.code.append([OP[op]] + list(args))
        return len(self.cur.code) - 1

    def here(self):
        return len(self.cur.code)

    def patch(self, at, target):
        self.cur.code[at][-1] = target

    def tmp(self):
        r = self.cur.temp
        self.cur.temp += 1
        self.cur.maxreg = max(self.cur.maxreg, self.cur.temp)
        return r

    def err(self, node, msg):
        raise CompileError("%s line %s: %s" % (self.cur.name, getattr(node, "lineno", "?"), msg))

    # ---- operands: a register (>= 0) or a constant (-1 - index into the constant pool)
    def konst(self, v):
        return -1 - self.consts.add(v)

    def is_local(self, r):
        return 0 <= r < self.cur.ntemp0

    # ---- statements
    def stmt(self, st):
        base = self.cur.temp
        try:
            self._stmt(st)
        finally:
            self.cur.temp = base

    def _stmt(self, st):
        if isinstance(st, ast.Expr):
            if isinstance(st.value, ast.Constant):
                return  # docstring
            self.expr(st.value)
            return
        if isinstance(st, (ast.Pass, ast.FunctionDef)):
            return  # nested defs are lifted
        if isinstance(st, ast.Assign):
            if len(st.targets) != 1:
                self.err(st, "chained assignment")
            self.assign(st.targets[0], st.value)
            return
        if isinstance(st, ast.AugAssign):
            if not isinstance(st.target, ast.Name):
                self.err(st, "augmented assignment to non-name")
            self.assign(st.target, ast.BinOp(left=ast.Name(id=st.target.id, ctx=ast.Load()), op=st.op, right=st.value))
            return
        if isinstance(st, ast.If):
            jf = []
            self.cond(st.test, False, jf)
            for s in st.body:
                self.stmt(s)
            if st.orelse:
                j2 = self.emit("JMP", -1)
                self.patch_all(jf)
                for s in st.orelse:
                    self.stmt(s)
                self.patch(j2, self.here())
            else:
                self.patch_all(jf)
            return
        if isinstance(st, ast.While):
            if st.orelse:
                self.err(st, "while-else")
            top = self.here()
            jf = []
            if not (isinstance(st.test, ast.Constant) and st.test.value is True):
                self.cond(st.test, False, jf)
            self.cur.loops.append([top, []])
            for s in st.body:
                self.stmt(s)
            self.emit("JMP", top)
            _, brks = self.cur.loops.pop()
            self.patch_all(jf + brks)
            return
        if isinstance(st, ast.For):
            self.for_range(st)
            return
        if isinstance(st, ast.Break):
            self.cur.loops[-1][1].append(self.emit("JMP", -1))
            return
        if isinstance(st, ast.Continue):
            top = self.cur.loops[-1][0]
            if top is None:  # for loop: jump to the increment, patched later
                self.cur.loops[-1].append(self.emit("JMP", -1))
            else:
                self.emit("JMP", top)
            return
        if isinstance(st, ast.Return):
            r = self.expr(st.value) if st.value is not None else self.konst(None)
            self.emit("RET", r)
            return
        if isinstance(st, ast.Raise):
            e = st.exc
            if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == "Stuck":
                msg = ast.unparse(e.args[0]) if e.args else ""
                if e.args and isinstance(e.args[0], ast.Constant):
                    msg = e.args[0].value
                self.emit("STUCK", self.consts.add(str(msg)))
                return
            self.err(st, "only raise Stuck(...)")
        if isinstance(st, ast.Assert):
            jt = []
            self.cond(st.test, True, jt)
            self.emit("STUCK", self.consts.add("assert " + ast.unparse(st.test)))
            self.patch_all(jt)
            return
        self.err(st, "unsupported statement %s" % type(st).__name__)

    def patch_all(self, jumps):
        for j in jumps:
            self.patch(j, self.here())

    def for_range(self, st):
        it = st.iter
        if not (isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range"
                and isinstance(st.target, ast.Name) and not st.orelse and 1 <= len(it.args) <= 2):
            self.err(st, "only for NAME in range(a[, b])")
        if len(it.args) == 1:
            lo, hi = self.konst(0), self.expr(it.args[0])
        else:
            lo, hi = self.expr(it.args[0]), self.expr(it.args[1])
        hreg = self.tmp()
        self.emit("MOV", hreg, hi)
        i = self.tmp()
        self.emit("MOV", i, lo)
        top = self.here()
        j = self.emit("CJF", OP["LT"], i, hreg, -1)
        self.emit("MOV", self.local(st.target, st.target.id), i)
        rec = [None, []]
        self.cur.loops.append(rec)
        for s in st.body:
            self.stmt(s)
        self.cur.loops.pop()
        brks, conts = rec[1], rec[2:]
        self.patch_all(conts)
        self.emit("ADD", i, i, self.konst(1))
        self.emit("JMP", top)
        self.patch_all([j] + brks)

    def local(self, node, name):
        if name not in self.cur.locals:
            self.err(node, "unknown local %s" % name)
        return self.cur.locals[name]

    def assign(self, target, value):
        if isinstance(target, ast.Name):
            self.expr(value, dst=self.local(target, target.id))
            return
        if isinstance(target, (ast.Tuple, ast.List)):
            names = target.elts
            if isinstance(value, ast.Tuple) and len(value.elts) == len(names):
                regs = []
                for v in value.elts:
                    r = self.expr(v)
                    if self.is_local(r):  # snapshot locals before any target is assigned
                        t = self.tmp()
                        self.emit("MOV", t, r)
                        r = t
                    regs.append(r)
                for n, r in zip(names, regs):
                    if not isinstance(n, ast.Name):
                        self.err(target, "nested target")
                    self.emit("MOV", self.local(n, n.id), r)
                return
            src = self.expr(value)
            if all(isinstance(n, ast.Name) for n in names):
                self.emit("UNPACK", src, len(names), *[self.local(n, n.id) for n in names])
                return
            regs = [self.tmp() for _ in names]
            self.emit("UNPACK", src, len(names), *regs)
            for n, r in zip(names, regs):
                if isinstance(n, ast.Name):
                    self.emit("MOV", self.local(n, n.id), r)
                elif isinstance(n, (ast.Tuple, ast.List)) and all(isinstance(x, ast.Name) for x in n.elts):
                    self.emit("UNPACK", r, len(n.elts), *[self.local(x, x.id) for x in n.elts])
                else:
                    self.err(target, "unsupported target")
            return
        self.err(target, "unsupported assignment target %s" % type(target).__name__)

    # ---- conditions: jump to a patched target when e's truth is `when`, fall through otherwise
    CMP = {ast.Eq: "EQ", ast.NotEq: "NE", ast.Lt: "LT", ast.LtE: "LE", ast.Gt: "GT", ast.GtE: "GE",
           ast.Is: "IS", ast.IsNot: "ISNOT"}

    def cond(self, e, when, jumps):
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.Not):
            self.cond(e.operand, not when, jumps)
            return
        if isinstance(e, ast.BoolOp):
            is_and = isinstance(e.op, ast.And)
            if is_and != when:
                # (and, jump when false) or (or, jump when true): any operand decides
                for v in e.values:
                    self.cond(v, when, jumps)
            else:
                # (and, jump when true) or (or, jump when false): all operands must agree
                skip = []
                for v in e.values[:-1]:
                    self.cond(v, not when, skip)
                self.cond(e.values[-1], when, jumps)
                self.patch_all(skip)
            return
        if isinstance(e, ast.Compare) and len(e.ops) == 1 and type(e.ops[0]) in self.CMP:
            a = self.expr(e.left)
            b = self.expr(e.comparators[0])
            jumps.append(self.emit("CJT" if when else "CJF", OP[self.CMP[type(e.ops[0])]], a, b, -1))
            return
        r = self.expr(e)
        jumps.append(self.emit("JT" if when else "JF", r, -1))

    # ---- expressions: return an operand; with dst, the value is put in register dst (and dst is returned)
    BIN = {ast.Add: "ADD", ast.Sub: "SUB", ast.Mult: "MUL", ast.FloorDiv: "FDIV", ast.Mod: "FMOD",
           ast.LShift: "SHL", ast.RShift: "SHR", ast.BitAnd: "AND", ast.BitOr: "OR", ast.BitXor: "XOR",
           ast.Pow: "POW"}

    def out(self, dst):
        return dst if dst is not None else self.tmp()

    def put(self, r, dst):
        if dst is not None and r != dst:
            self.emit("MOV", dst, r)
            return dst
        return r

    def expr(self, e, dst=None):
        if isinstance(e, ast.Constant):
            if isinstance(e.value, (int, str, bool, float)) or e.value is None:
                return self.put(self.konst(e.value), dst)
            self.err(e, "constant %r" % (e.value,))
        if isinstance(e, ast.Name):
            if e.id in self.cur.locals:
                return self.put(self.cur.locals[e.id], dst)
            if e.id in ("True", "False", "None"):
                return self.put(self.konst({"True": True, "False": False, "None": None}[e.id]), dst)
            v = self.global_value(e.id)
            if isinstance(v, dict):
                self.err(e, "a dict used as a value")
            return self.put(self.konst(v), dst)
        if isinstance(e, ast.BinOp):
            if isinstance(e.op, ast.Mod) and isinstance(e.left, ast.Constant) and isinstance(e.left.value, str):
                return self.fmt(e, dst)
            op = self.BIN.get(type(e.op))
            if op is None:
                self.err(e, "operator %s" % type(e.op).__name__)
            a = self.expr(e.left)
            b = self.expr(e.right)
            d = self.out(dst)
            self.emit(op, d, a, b)
            return d
        if isinstance(e, ast.UnaryOp):
            if isinstance(e.op, ast.UAdd):
                return self.expr(e.operand, dst)
            a = self.expr(e.operand)
            d = self.out(dst)
            if isinstance(e.op, ast.USub):
                self.emit("NEG", d, a)
            elif isinstance(e.op, ast.Not):
                self.emit("NOT", d, a)
            else:
                self.err(e, "unary op")
            return d
        if isinstance(e, ast.BoolOp):
            d = self.tmp()  # never dst: a later operand may read the variable being assigned
            jumps = []
            for i, v in enumerate(e.values):
                self.emit("MOV", d, self.expr(v))
                if i < len(e.values) - 1:
                    jumps.append(self.emit("JF" if isinstance(e.op, ast.And) else "JT", d, -1))
            self.patch_all(jumps)
            return self.put(d, dst)
        if isinstance(e, ast.IfExp):
            d = self.out(dst)  # only one branch runs, and it reads its operands before d is written
            jf = []
            self.cond(e.test, False, jf)
            self.expr(e.body, dst=d)
            j2 = self.emit("JMP", -1)
            self.patch_all(jf)
            self.expr(e.orelse, dst=d)
            self.patch(j2, self.here())
            return d
        if isinstance(e, ast.Compare):
            if len(e.ops) == 1:
                d = self.out(dst)
                left = self.expr(e.left)
                op, right = e.ops[0], e.comparators[0]
                if isinstance(op, (ast.In, ast.NotIn)):
                    self.membership(d, left, right, isinstance(op, ast.NotIn))
                else:
                    self.emit(self.CMP[type(op)], d, left, self.expr(right))
                return d
            d = self.tmp()
            jumps = []
            left = self.expr(e.left)
            for i, (op, right) in enumerate(zip(e.ops, e.comparators)):
                if isinstance(op, (ast.In, ast.NotIn)):
                    self.membership(d, left, right, isinstance(op, ast.NotIn))
                else:
                    r = self.expr(right)
                    self.emit(self.CMP[type(op)], d, left, r)
                    left = r
                if i < len(e.ops) - 1:
                    jumps.append(self.emit("JF", d, -1))
            self.patch_all(jumps)
            return self.put(d, dst)
        if isinstance(e, ast.Tuple):
            regs = [self.expr(x) for x in e.elts]  # expressions never assign locals, so no copies are needed
            d = self.out(dst)
            self.emit("TUP", d, len(regs), *regs)
            return d
        if isinstance(e, ast.Subscript):
            return self.subscript(e, dst)
        if isinstance(e, ast.Call):
            return self.call(e, dst)
        self.err(e, "unsupported expression %s" % type(e).__name__)

    def membership(self, d, left, right, negate):
        if isinstance(right, ast.Name) and right.id not in self.cur.locals:
            v = self.global_value(right.id)
            if isinstance(v, dict):
                self.emit("IND", d, left, self.dict_id(right.id, v))
                if negate:
                    self.emit("NOT", d, d)
                return
        if isinstance(right, (ast.Tuple, ast.Name)):
            self.emit("IN", d, left, self.expr(right))
            if negate:
                self.emit("NOT", d, d)
            return
        self.err(right, "membership test needs a tuple or constant dict")

    def dict_id(self, name, v):
        if name not in self.dict_ids:
            self.dict_ids[name] = self.consts.add_dict(v)
        return self.dict_ids[name]

    def subscript(self, e, dst):
        sl = e.slice
        if isinstance(e.value, ast.Name) and e.value.id not in self.cur.locals:
            v = self.global_value(e.value.id)
            if isinstance(v, dict):
                k = self.expr(sl)
                d = self.out(dst)
                self.emit("IDXD", d, k, self.dict_id(e.value.id, v))
                return d
        a = self.expr(e.value)
        if isinstance(sl, ast.Slice):
            if sl.step is not None:
                self.err(e, "slice step")

            def cint(x, dflt):
                if x is None:
                    return dflt
                if isinstance(x, ast.Constant) and isinstance(x.value, int):
                    return x.value
                if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub) and isinstance(x.operand, ast.Constant):
                    return -x.operand.value
                self.err(e, "slice bounds must be constants")
            lo, hi = cint(sl.lower, 0), cint(sl.upper, 1 << 30)
            d = self.out(dst)
            self.emit("SLICE", d, a, lo + (1 << 31), hi + (1 << 31))
            return d
        k = self.expr(sl)
        d = self.out(dst)
        self.emit("IDX", d, a, k)
        return d

    def fmt(self, e, dst):
        f = e.left.value
        if isinstance(e.right, ast.Tuple):
            regs = [self.expr(x) for x in e.right.elts]
        else:
            regs = [self.expr(e.right)]
        d = self.out(dst)
        self.emit("FMT", d, self.consts.add(f), len(regs), *regs)
        return d

    def call(self, e, dst):
        fn = e.func
        if isinstance(fn, ast.Attribute):
            if fn.attr == "bit_length" and not e.args:
                a = self.expr(fn.value)
                d = self.out(dst)
                self.emit("BL", d, a)
                return d
            self.err(e, "method call %s" % fn.attr)
        if not isinstance(fn, ast.Name):
            self.err(e, "call of a non-name")
        name = fn.id
        if e.keywords:
            self.err(e, "keyword arguments")
        args = e.args
        un = {"abs": "ABS", "bl": "BL", "bool": "BOOL", "int": "INT", "len": "LEN"}
        if name in un and name not in self.trees:
            if len(args) != 1:
                self.err(e, name + " takes one argument")
            a = self.expr(args[0])
            d = self.out(dst)
            self.emit(un[name], d, a)
            return d
        if name in ("min", "max") and name not in self.trees:
            if len(args) < 2:
                self.err(e, "min/max of an iterable")
            regs = [self.expr(x) for x in args]
            d = self.tmp()  # not dst: the arguments may read it
            self.emit("MIN" if name == "min" else "MAX", d, regs[0], regs[1])
            for r in regs[2:]:
                self.emit("MIN" if name == "min" else "MAX", d, d, r)
            return self.put(d, dst)
        if name == "_Z" and len(args) == 1:
            return self.expr(args[0], dst)  # gmpy2.mpz / int constructor: integers are already exact
        if name == "str" and len(args) == 1:
            r = self.expr(args[0])
            d = self.out(dst)
            self.emit("FMT", d, self.consts.add("%s"), 1, r)
            return d
        if name == "divmod":
            a = self.expr(args[0])
            b = self.expr(args[1])
            q, r = self.tmp(), self.tmp()
            self.emit("FDIV", q, a, b)
            self.emit("FMOD", r, a, b)
            d = self.out(dst)
            self.emit("TUP", d, 2, q, r)
            return d
        if name == "cycle_accel":
            if not (isinstance(args[0], ast.Name) and len(args) == 2):
                self.err(e, "cycle_accel(RULES, s)")
            rid = self.rules_id(args[0].id)
            s = self.expr(args[1])
            d = self.out(dst)
            self.emit("CYCLE", d, rid, s)
            return d
        extra = []
        if name in self.lifted:
            lname, free = self.lifted[name]
            extra = free
            name = lname
            if lname not in self.funcs:
                saved = self.cur
                self.compile_func(lname, self.trees[lname], extra=free)
                self.cur = saved
        elif name not in self.trees:
            self.err(e, "call of unknown function %s" % name)
        regs = [self.expr(x) for x in args] + [self.cur.locals[v] for v in extra]
        if name not in self.funcs:
            saved = self.cur
            self.compile_func(name, self.trees[name])
            self.cur = saved
        d = self.out(dst)
        self.emit("CALL", self.order.index(name), d, len(regs), *regs)
        return d

    def rules_id(self, name):
        """RULES of maps/_cycle.py as a constant: tag -> [(conds, rhs)], flattened into the constant pool."""
        rules = self.global_value(name)
        flat = []
        for tag, lst in rules.items():
            rl = []
            for conds, rhs in lst:
                cc = tuple((1 if op == "=" else 2, c) for op, c in conds)
                if rhs is None:
                    rr = None
                else:
                    tag2, forms = rhs
                    rr = (tag2, tuple((c, tuple((i, k) for i, k in co)) for c, co in forms))
                rl.append((cc, rr))
            flat.append((tag, tuple(rl)))
        return self.consts.add(tuple(flat))


# ---- output

def hexs(s):
    return s.encode().hex() or "-"


def write_gmb(c, m, out):
    L = []
    L.append("GMB 1")
    L.append("slug %s" % c.slug)
    L.append("machine %s" % m.MACHINE)
    L.append("vars %d %s" % (len(m.VARS), " ".join(hexs(v) for v in m.VARS)))
    L.append("start %d" % c.consts.add(tuple(m.START)))
    entry = {}
    for nm in ("step", "accel", "margin"):
        entry[nm] = c.order.index(nm) if nm in c.funcs else -1
    L.append("entry %d %d %d" % (entry["step"], entry["accel"], entry["margin"]))
    L.append("consts %d" % len(c.consts.vals))
    for v in c.consts.vals:
        if v is None:
            L.append("N")
        elif isinstance(v, bool):
            L.append("B %d" % int(v))
        elif isinstance(v, int):
            L.append("I %x" % v if v >= 0 else "I -%x" % -v)
        elif isinstance(v, str):
            L.append("S %s" % hexs(v))
        elif isinstance(v, float):
            L.append("F %s" % v.hex())
        else:
            L.append("T %d %s" % (len(v), " ".join(str(c.consts.index[c.consts.key(x)]) for x in v)))
    L.append("dicts %d" % len(c.consts.dicts))
    for d in c.consts.dicts:
        L.append("%d %s" % (len(d), " ".join("%d %d" % kv for kv in d)))
    L.append("funcs %d" % len(c.order))
    for nm in c.order:
        f = c.funcs[nm]
        L.append("func %s %d %d %d" % (hexs(nm), len(f.params), f.nregs, len(f.code)))
        for ins in f.code:
            L.append(" ".join(str(x) for x in ins))
    L.append("end")
    with open(out, "w") as fo:
        fo.write("\n".join(L) + "\n")


def compile_slug(slug, out):
    m = importlib.import_module("maps." + slug)
    c = Compiler(m, slug)
    for nm in ("step", "accel", "margin"):
        if nm in c.trees:
            c.func_index(nm)
    if "step" not in c.funcs:
        raise CompileError("no step")
    write_gmb(c, m, out)
    return c


def main(a):
    if a and a[0] == "--all":
        outdir = a[1]
        os.makedirs(outdir, exist_ok=True)
        ok = bad = 0
        for f in sorted(os.listdir(os.path.join(SWEEP, "maps"))):
            if f.startswith("m_") and f.endswith(".py"):
                slug = f[:-3]
                try:
                    compile_slug(slug, os.path.join(outdir, slug + ".gmb"))
                    ok += 1
                except CompileError as ex:
                    bad += 1
                    print("FAIL", slug, ex)
        print("compiled %d, failed %d" % (ok, bad))
        return
    slug = a[0]
    out = a[1] if len(a) > 1 else slug + ".gmb"
    compile_slug(slug, out)


if __name__ == "__main__":
    main(sys.argv[1:])
