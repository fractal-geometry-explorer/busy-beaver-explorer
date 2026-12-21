# Brief: try the techniques of the recent proofs on open holdouts

Background: in the last 3 days busycoq PRs 78-109 decided 32 BB(6) holdouts. Technique notes (precise, per proof)
are in /mnt/project-files/recent-proofs-followup/techniques/*.md; the proof files are in .../prs/<PR>/ and the authors'
write-ups in .../bodies/<PR>.md. The repository is /home/user/busy-beaver-explorer (read it; holdouts/<machine>/
status.json and README.md hold what is known about each machine; tools/ has C and Python simulators, accelerators,
a Lean library; tools/coq/t4engine is our retargeting of DeepMind's PR 93 engine).

Rules:
- Do NOT commit, push, or call any GitHub API. Don't edit the repository checkout; work in your own directory
  /mnt/project-files/recent-proofs-followup/<your name>/ (a network mount: use a trailing slash on its path, don't
  search the whole of /mnt/project-files, write big scratch files under /tmp instead) and copy what matters there.
- Coq is not installed in this container. If you need it, install Coq 8.20.1 (see
  /mnt/project-files/busycoq-prs/78-96-compile/run1.sh for how earlier threads did it, or use opam/nix) and use
  busycoq's BB6 branch (/mnt/project-files/busycoq-prs/BB6-branch-33209bc.tar.gz). Lean 4.34.0: repo scripts/setup-lean.sh.
- Refer to machines by their full names as in /mnt/project-files/BB6_holdouts_608.txt.
- Be honest about evidence levels: proved (Coq/Lean compiled), computed (exact accelerated run), observed.

Goal: for your assigned machines, find out whether the named technique applies. Concretely: (1) reproduce the
machine's structure with an exact accelerated simulation; (2) state the invariant or macro step the technique needs
and test whether it holds (symbolically for all parameters where possible); (3) if a halt or a closed invariant is
found, push it as far as you can toward a checked proof (a Coq file on busycoq's Individual62 definitions, following
the PR's template, is the best outcome; a Lean proof in the repo's style is also good). Stop when a proof compiles or
when you have clear evidence the technique does not apply, and say why. Budget: several hours of work; use
background processes for long runs.

Write NOTES.md in your directory: result per machine, evidence level, what was tried, what would come next.
Finish with a report under 300 words.
