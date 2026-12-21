#!/usr/bin/env python3
"""Append an oracle driver (stdin/stdout) to an extracted word-run core file and compile it.

Protocol (one command per line):
  S <state>        -> one stepMacro: prints the successor state, or HALT
  T <n> <k> <state> -> up to n steps, prints every k-th state (index:state) and the last; HALT@i if it halts
  I                -> prints s0
State text: MODE;r,r;r,r;Tok:d,Tok:d;Tok:d  (stacks top first)."""
import re, sys, subprocess, os

LEANDIR = '/tmp/tc/lean-4.35.0-rc4-linux'


def ctors(text):
    body = text.split('where', 1)[1] if 'where' in text else text.split(':=', 1)[1]
    body = body.split('deriving')[0]
    return re.findall(r'\|\s*([A-Za-z_][A-Za-z_0-9\']*)', body)


def make(core, out, s0name=None, origs=(), withV=True):
    src = open(core).read()
    wit = set()
    for p in origs:
        for n, nm in re.findall(r'iterWordMacro stepMacro (\d+) s[0₀] = some ([A-Za-z0-9_]+)', open(p).read()):
            if re.search(r'def ' + re.escape(nm) + r'\s*:', src): wit.add((int(n), nm))
    wit = sorted(wit)
    witcode = '\n'.join('        stdout.putStrLn ("%d:" ++ showSys %s)' % (n, nm) for n, nm in wit) or '        pure ()'
    sm = re.search(r'def stepMacro \(s : (\w+)\)', src).group(1)
    m = re.search(r'abbrev (' + sm + r')\s*:=\s*WordSysState\s+(\w+)\s+(\w+)\s+(\w+)\s+(\d+)\s+(\d+)', src)
    if not m:
        m = re.search(r'abbrev (\w+)\s*:\s*Type\s*:=\s*WordSysState\s+(\w+)\s+(\w+)\s+(\w+)\s+(\d+)\s+(\d+)', src)
    sysn, modeT, tlT, trT, nl, nr = m.groups()
    def ind(name):
        mm = re.search(r'inductive ' + name + r'\b(.*?)(?=\n\S)', src, re.S)
        return ctors(mm.group(1))
    modes, tl, tr = ind(modeT), ind(tlT), ind(trT)
    if s0name is None:
        for cand in ('s0', 's₀', 'sInit', 'initState', 'start'):
            if re.search(r'def ' + cand + r'\s*:', src):
                s0name = cand; break
    ns = re.findall(r'^namespace (\S+)', src, re.M)[-1]
    def parser(fn, T, cs):
        lines = ['private def %s : String → Option %s' % (fn, T)]
        lines += ['  | "%s" => some .%s' % (c, c) for c in cs]
        lines += ['  | _ => none']
        return '\n'.join(lines)
    def shower(fn, T, cs):
        lines = ['private def %s : %s → String' % (fn, T)]
        lines += ['  | .%s => "%s"' % (c, c) for c in cs]
        return '\n'.join(lines)
    hasV = withV and re.search(r'def ValidState \(s : ' + sysn + r'\)', src) is not None
    vdef = ('private instance : DecidablePred ValidState := fun s => by unfold ValidState; infer_instance\n'
            'private def vOk (s : %s) : Bool := decide (ValidState s)' % sysn) if hasV else ''
    vcmd = ('    | ["V", st] =>\n        match parseSys st with\n        | none => stdout.putStrLn "PARSE"\n'
            '        | some s => stdout.putStrLn (if vOk s then "T" else "F")') if hasV else ''
    drv = f'''
{parser('pMode', modeT, modes)}
{parser('pTL', tlT, tl)}
{parser('pTR', trT, tr)}
{shower('sMode', modeT, modes)}
{shower('sTL', tlT, tl)}
{shower('sTR', trT, tr)}
private def showFrames {{T : Type}} (f : T → String) (xs : List (T × ℕ)) : String :=
  ",".intercalate (xs.map fun (t, d) => f t ++ ":" ++ toString d)
private def showNats (xs : List ℕ) : String := ",".intercalate (xs.map toString)
private def showSys (s : {sysn}) : String :=
  sMode s.mode ++ ";" ++ showNats (BusyBeaver.regsToList _ s.regsL) ++ ";" ++
  showNats (BusyBeaver.regsToList _ s.regsR) ++ ";" ++ showFrames sTL s.L ++ ";" ++ showFrames sTR s.R
private def parseFrames {{T : Type}} (p : String → Option T) (s : String) : Option (List (T × ℕ)) :=
  if s.isEmpty then some [] else
  (s.splitOn ",").mapM fun fr =>
    match fr.splitOn ":" with
    | [a, b] => do let t ← p a; let d ← b.toNat?; pure (t, d)
    | _ => none
private def parseNats (s : String) : Option (List ℕ) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM String.toNat?
private def parseSys (s : String) : Option {sysn} :=
  match s.splitOn ";" with
  | [m, rl, rr, l, r] => do
      let m ← pMode m; let rl ← parseNats rl; let rr ← parseNats rr
      let l ← parseFrames pTL l; let r ← parseFrames pTR r
      pure ⟨m, BusyBeaver.regsOfList _ rl, BusyBeaver.regsOfList _ rr, l, r⟩
  | _ => none
private partial def runT (s : {sysn}) (i n k : ℕ) (out : IO.FS.Stream) : IO Unit := do
  if i ≥ n then out.putStrLn s!"END@{{i}}:{{showSys s}}"; return
  match stepMacro s with
  | none => out.putStrLn s!"HALT@{{i}}:{{showSys s}}"
  | some s' =>
      if (i + 1) % k == 0 then out.putStrLn s!"{{i+1}}:{{showSys s'}}"
      runT s' (i + 1) n k out
{vdef}
partial def wrMain : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := (line.toList.filter (fun c => c != (Char.ofNat 10) && c != (Char.ofNat 13))).asString
    let ws := line.splitOn " "
    match ws with
    | ["I"] => stdout.putStrLn (showSys {s0name})
{vcmd}
    | ["W"] => do
{witcode}
        stdout.putStrLn "DONE"
    | ["S", st] =>
        match parseSys st with
        | none => stdout.putStrLn "PARSE"
        | some s => match stepMacro s with
          | none => stdout.putStrLn "HALT"
          | some s' => stdout.putStrLn (showSys s')
    | ["T", n, k, st] =>
        match parseSys st, n.toNat?, k.toNat? with
        | some s, some n, some k => runT s 0 n k stdout; stdout.putStrLn "DONE"
        | _, _, _ => stdout.putStrLn "PARSE"
    | _ => stdout.putStrLn "?"
    stdout.flush
'''
    idx = src.rfind('end ' + ns)
    src2 = src[:idx] + drv + '\n' + src[idx:] + f'\ndef main : IO Unit := {ns}.wrMain\n'
    open(out, 'w').write(src2)
    return dict(hasV=hasV, nwit=len(wit), sys=sysn, mode=modeT, tokL=tlT, tokR=trT, nl=int(nl), nr=int(nr), modes=modes, tl=tl, tr=tr, s0=s0name, ns=ns)


if __name__ == '__main__':
    wv = os.environ.get('NOV') is None
    info = make(sys.argv[1], sys.argv[2], origs=sys.argv[3:], withV=wv)
    print(info)
