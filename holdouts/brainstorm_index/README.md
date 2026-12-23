# Brainstorm index

One index of every item of every brainstorm or leads list written in this project, and what became of it:
[`holdouts/BRAINSTORM_INDEX.md`](../BRAINSTORM_INDEX.md). It exists because ideas come back. On 21 December a thread
was started on a residue invariant that had already been answered "no" a week earlier in #914.

**Before starting a search, look it up:**

```
python3 holdouts/brainstorm_index/lookup.py 1RB0LD_1LC1RE          # a machine name, or its start
python3 holdouts/brainstorm_index/lookup.py residue invariant F05  # words
python3 holdouts/brainstorm_index/lookup.py dec14-10               # one item in full
```

For a machine, the lookup also prints the result notes that read as negative for it and its row in the
[negative-results matrix](../negative_results/README.md) (which sweeps were run on it and how each ended).

## Files

| file | what |
|---|---|
| `lists/` | copies of the 13 lists (16 November to 23 December 2026; 468 items). Originals: the project's shared folder, `notes/` and `leads-50-2026120{5,6,7}/LEADS.md` |
| `extract.py` | parses the lists into `items.json` (id such as `dec14-10`, title, text, machines named) |
| `merge_train_descriptions.md`, `merge_train_landed.md`, `merge_train_waiting.txt` | copies of the merge train's log: one line per patch, which pull request each landed in, which were still waiting |
| `pr_dates.json` | pull request, merge date and title, from `git log` |
| `threads.json` | hand-kept: which thread took which item, its state, and a one-sentence result. Filled for the lists of 21 and 23 December |
| `build.py` | joins all of it with `recent.d`, each machine's `status.json` and the negative-results matrix, and writes `BRAINSTORM_INDEX.md` |
| `lookup.py` | the lookup above |

## How an item gets its outcome

| how | meaning | how far to trust it |
|---|---|---|
| `cited` | a merge-train patch names the list and the item | sure |
| `cited?` | a patch says only "lead 41" or "item 15"; the list is the one whose item of that number reads most like the patch | checked by eye on 23 December; a few may be wrong |
| `thread` | `threads.json` names the thread; patches whose description names that thread are linked too | sure for the link; the one-sentence results marked *(unchecked)* were not read in full |
| `similar` | nothing names the item, but a later result note or patch on the same machines reads like it | a pointer to open, not a claim that the item was done |
| `none` | no later work found | the item may still have been done under other words |

The lists of November have no citations, because the merge train and its habit of naming items began on 5 December,
so their rows are all `similar` or `none`. **neg** is set when the cited patch's description, or the thread's result,
reports a negative result; it is a word match on the description, so read the patch before relying on it.

## Keeping it current

```
python3 holdouts/brainstorm_index/build.py --refresh   # where the shared folder is mounted: re-copy the merge-train log, re-read git log
python3 holdouts/brainstorm_index/build.py             # anywhere: rebuild from the committed copies
python3 holdouts/brainstorm_index/build.py --check     # exit 1 if BRAINSTORM_INDEX.md is stale
```

- A new list: copy it into `lists/` as `YYYY-MM-DD-name.md`, add one line to `LISTS` in `extract.py`, run
  `extract.py` then `build.py`.
- A thread that took an item: add `"<item id>": {"title": ..., "state": ..., "result": ..., "negative": true}` to
  `threads.json`. Naming the item in the patch's line of the merge-train log ("brainstorm-50-dec23 item 7") links it
  without any edit here.
- The index reads `recent.d` and every `status.json`, so it goes stale with each merge train. The merge thread
  rebuilds it along with the other generated files.
