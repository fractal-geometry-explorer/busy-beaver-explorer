#!/usr/bin/env python3
"""Add a halts-iff map to DeepMind's one-sided word-stack reduction files (google-deepmind/cryptids PR 109).

Run from a cryptids checkout at the PR head, after `lake exe cache get`:
    python3 append.py probe  GOALFILE...   # append elab_A + #osws_show, build, print the witnesses
    python3 append.py final  GOALFILE...   # restore, append elab_A + thm_A (+ suffix_B), using the probed witnesses
GOALFILE is the module with `has_one_sided_word_stack_reduction_tm` (the machine's file, or its Proof.lean where
DeepMind split the proof). Part A goes there; part B (the theorem on the loaded table `target`) goes in the file
with `target_eq_target_tm` (the same file, or the parent file). DeepMind's text is left byte-identical: everything
added comes after it. Witnesses are read off the proof term by Lean (osws_part%), not parsed from the text."""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PROBED = os.path.join(HERE, "probed.json")


def module(path):
    return path[:-5].replace("/", ".")


def namespace(src):
    return re.findall(r"^namespace (BusyBeaver\.\S+)", src, re.M)[-1].split(".", 1)[1]


def top_of(path):
    src = open(path).read()
    return path if "target_eq_target_tm" in src else os.path.dirname(path) + ".lean"


def restore(*paths):
    subprocess.run(["git", "checkout", "-q", "--"] + list(paths), check=True)


def fill(text, sub):
    for k, v in sub.items():
        text = text.replace("@@" + k + "@@", v)
    return text


def tm_name(src):
    return re.search(r"theorem has_one_sided_word_stack_reduction_tm\s*:\s*HasOneSidedWordStackReduction (\w+)", src).group(1)


def probe(paths):
    res = json.load(open(PROBED)) if os.path.exists(PROBED) else {}
    for p in paths:
        restore(p)
        src = open(p).read()
        ns = namespace(src)
        with open(p, "a") as f:
            f.write(open(os.path.join(HERE, "elab_A.lean")).read())
            f.write(f"\nnamespace BusyBeaver.{ns}\n#osws_show has_one_sided_word_stack_reduction_tm\nend BusyBeaver.{ns}\n")
        out = subprocess.run(["lake", "build", module(p)], capture_output=True, text=True).stdout
        m = re.search(r"OSWS parts=(\d+) guard=<<(.*?)>> eval=<<(.*?)>> step=<<(.*?)>> s0=<<(.*?)>>", out, re.S)
        restore(p)
        if not m:
            print(p, "PROBE FAILED", out[-2000:])
            continue
        res[p] = dict(zip(["parts", "GUARD", "EVAL", "STEP_FN", "S0"], m.groups()), NS=ns, TM=tm_name(src))
        print(p, res[p])
        json.dump(res, open(PROBED, "w"), indent=1, ensure_ascii=False)


def final(paths):
    res = json.load(open(PROBED))
    for p in paths:
        top = top_of(p)
        restore(p, top)
        r = dict(res[p])
        src = open(p).read()
        w = re.search(r"theorem has_one_sided_word_stack_reduction_tm[^\n]*\n\s+(\w+)\.toHasOneSidedWordStackReduction", src)
        if r["parts"] == "1" and w:
            # goal proof is `W.toHasOneSidedWordStackReduction` for a OneSidedWordStackWitness W: use its fields
            W = w.group(1)
            body = src[src.index(f"def {W} "):]
            for key, fld in (("GUARD", "guard"), ("EVAL", "evalStackCfg"), ("STEP_FN", "stepStack"), ("S0", "s₀")):
                r[key] = re.search(rf"^  {fld} := (\S+)\s*$", body, re.M).group(1)
            r["WITNESS"] = W
        name = r["NS"].split("M_", 1)[1].replace("HHH", "---")
        sub = dict(r, NAME=name, THM="has_one_sided_word_stack_reduction_tm")
        with open(p, "a") as f:
            thm = open(os.path.join(HERE, "thm_A.lean")).read()
            if "WITNESS" in r:
                for i, fld in ((31, "step_sound"), (32, "step_none_halts"), (36, "init_valid"), (38, "init_reaches")):
                    thm = thm.replace(f"osws_part% @@THM@@ {i}", f"{r['WITNESS']}.{fld}")
                thm = thm.replace("from the soundness proofs inside the reduction's goal proof",
                                  "from the fields of the reduction's witness `" + r["WITNESS"] + "`")
                f.write("\n/-! ## Halts-iff map (appended in busy-beaver-explorer, not part of DeepMind's file) -/\n")
            else:
                f.write(open(os.path.join(HERE, "elab_A.lean")).read())
            f.write(fill(thm, sub))
        with open(top, "a") as f:
            f.write(fill(open(os.path.join(HERE, "suffix_B.lean" if top == p else "suffix_B_split.lean")).read(), sub))
        print(p, "->", top)


if __name__ == "__main__":
    {"probe": probe, "final": final}[sys.argv[1]](sys.argv[2:])
