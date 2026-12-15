"""Make wcl.ml from the extracted engine wceng.ml (pr93-neighbours/eng): adds call_hook around doCallsD and
sweep_hook in sweepRight, so clog.ml can log every call. Usage: python3 mkwcl.py wceng.ml > wcl.ml"""
import sys
s = open(sys.argv[1]).read()
a = "  let doCallsD df db rtail h allowDefect =\n"
assert s.count(a) == 1
s = s.replace(a, "  let doCallsD_orig df db rtail h allowDefect =\n")
b = "  (** val doCallsDUpto :"
w = """  let call_hook = ref (fun (_:coq_Digits) (_:coq_Digits) (_:coq_Runs) (_:n) (_:bool) (_:(((n, coq_Digits) prod, coq_Digits) prod, coq_Runs) prod option) -> ())
  let doCallsD df db rtail h allowDefect =
    let r = doCallsD_orig df db rtail h allowDefect in !call_hook df db rtail h allowDefect r; r

"""
s = s.replace(b, w + b, 1)
c = "  let sweepRight l0 df db =\n"
s = s.replace(c, "  let sweep_hook = ref (fun (_:coq_Digits) (_:coq_Digits) -> ())\n  let sweepRight l0 df db =\n    !sweep_hook df db;\n", 1)
sys.stdout.write(s)
