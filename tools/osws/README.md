# osws: run DeepMind's one-sided word-stack reductions through their own Lean step functions

For the 29 `HasOneSidedWordStackReduction` files of google-deepmind/cryptids (pull request 68, merged as
`ab67d84`). Needs a cryptids checkout built with `lake build` (Lean v4.35.0-rc4) at `$CRYPTIDS`; outputs go to
`$OSWS_OUT` (default `.`). Results and their meaning: `holdouts/recent-proofs/followup/pr68-onesided-screen.md`.

| file | what it does |
|---|---|
| `gen.py M_<name> orbit\|svc OUT.lean` | writes a Lean driver that imports the machine's `Proof` module. `orbit` prints the orbit of `s₀` under `stepStack` (env `N`). `svc` reads states from file `$IN`, prints `evalOneSidedValid guardSpec s` and the state after `$K` steps (or `HALT i`). Put the driver in `$CRYPTIDS/Scratch/` as `O_<name>.lean` / `S_<name>.lean` and run `lake env lean` on it |
| `svc.py` | Python wrapper around the `svc` driver |
| `ana.py ORBIT.txt` | orbit summary and translated-cycle search |
| `basin.py M_<name> maxLen maxC K` | every valid state with small stacks, run K steps; counts the ones that halt |
| `onesided.py M_<name> maxLen maxC nsamp` | direct one-sided screen: orbit states (mode, structured side) with short plain sides |
| `closed.py M_<name> a C per rounds one` | window screen: classes of mode + top `a` structured elements, counts capped at `C`, closed by sampling real steps |
| `iso.py M_X M_Y` | searches a renaming under which two reduced systems agree on small states, then checks whether the orbits meet |
