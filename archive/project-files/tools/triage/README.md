# Long-run triage, automated

Recomputes the compute triage of `notes/compute-triage-20261204.md` from the longrun jobs folder (work item 49 of
`leads-50-20261205/LEADS.md`). A scheduled task runs it every day at 05:23 UTC in the thread "Automate the long-run
triage check" and messages the owner threads of flagged jobs.

```
python3 /mnt/project-files/tools/triage/triage.py            # report to stdout, reports/<stamp>.md, LATEST.md; exit 1 if anything needs action
python3 /mnt/project-files/tools/triage/triage.py --no-save  # same, writes nothing
```

It takes about a minute (most of it is `longrun.py status`).

## What it computes

- **Progress** of each hunt, read from its newest checkpoint generations (a regex on the PROGRESS line, or a field of a
  checkpoint file, as `hunts.json` says).
- **Rate**: progress per core-day of the job's own run time (`run_s` in each generation's MANIFEST), over the widest
  window available: the kept generations plus every earlier triage run (`history.json`, 40 points per job).
- **lambda** = expected halts per core-day, for hunts with a hazard model: `hazard_per_decade` (h halts per tenfold
  of progress) or `hazard_per_doubling`. Also lambda at the cap (assuming the raw rate stays constant) and core-days
  to the cap.

## Flags

| Flag | Meaning |
|---|---|
| PAST_CAP | progress reached the cap and the job is running or stalled (stop it, or don't relaunch) |
| BELOW_THRESHOLD | lambda under 0.005 while running |
| SHOULD_BE_STOPPED | a keep-stopped or verification-only job is running |
| NEEDS_RELAUNCH | a job that should run is STALLED below its cap |
| NEVER_STARTED | a recommended hunt with no job at all (parked hunts excluded) |
| NO_PROGRESS | the progress number could not be read |
| NEAR_CAP | under 1 core-day to the cap (heads-up only, not an action) |

Running jobs that match no rule are listed separately; most are sweeps or checks, not hunts.

## Changing a rule

Edit your hunt's entry in `hunts.json` (cap, hazard, note, expect). That is the "owner override" the 4 Dec triage asks
for: write the better estimate there and the next run uses it. Add an entry for a new hunt; set `"recommended": true`
for a hunt that should be started (it is flagged NEVER_STARTED until a job with a matching id exists), or
`"model": "parked"` for one the person has parked.
