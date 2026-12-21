# Long computations that survive machine restarts (`longrun`)

Read this before starting any computation that will take more than about 30 minutes.
Tool: `/mnt/project-files/tools/longrun/longrun.py` (Python standard library only). Jobs: `/mnt/project-files/jobs/<job>/`.

## Why

Facts about the thread machines, measured on 27 November 2026:

- A thread's machine is shut down a few minutes after the thread goes idle, and processes started with `nohup` or `&` die with it, silently (tested: a detached job died 3 to 4 minutes after the turn ended; the next wake-up was a fresh boot). Treat everything outside `/mnt/project-files/` (including `/tmp` and the repo checkout) as gone afterwards.
- A background command (Bash with `run_in_background`) keeps the machine awake, but is killed at its time limit, at most 2 hours. The kill is immediate (`SIGKILL`): the program gets no chance to save.
- `/mnt/project-files/` is a network mount with a local write cache. A file reaches the server about 5 s after it was last closed, and other machines see it after 8 to 10 s. **A file that is rewritten every few seconds is never uploaded at all** (tested: rewritten every 2 s, invisible to another machine for 100 s). If the machine dies before the upload, the file is lost or stale on the server, with no error.
- There is no cross-machine file locking. `O_EXCL`, `flock` and `mkdir` only exclude processes on the same machine.

So: checkpoint on local disk, publish finished checkpoints to the mount as new write-once files with hashes, keep several, verify on resume, and run in chunks shorter than 2 hours.

## The pattern in one minute

1. Make your program follow the **checkpoint contract** (next section).
2. Register it once:

   ```
   L=/mnt/project-files/tools/longrun/longrun.py
   python3 $L init <job-id> --title "<what and why>" --machine "<full TNF name>" --owner "<your thread title>" \
       --src sim.c --src helper.py --build "gcc -O2 -o sim sim.c" --run "./sim --target 6e12" \
       --verify "python3 helper.py --check-ckpt"
   ```

   The source is copied into the job folder, so any thread's machine can build and continue the job. Use a job id that starts with the machine's TNF name, e.g. `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD-halt-hunt`.
3. Run a chunk as a **background command with the 2-hour limit** (Bash `run_in_background: true`, `timeout: 7200000`):

   ```
   python3 /mnt/project-files/tools/longrun/longrun.py run <job-id> [<job-id> ...] --who "<your thread title>"
   ```

   A chunk lasts 110 minutes by default, then stops the program, publishes a final checkpoint and exits with code 10. (The harness reports that as "failed with exit code 10"; it is the normal end of a chunk. Exit codes: 0 done, 10 chunk ended, 2 crashed, 3 failed or stopped, 4 someone else is running it.) Several job ids run in parallel (one core each; the machines have 4 cores).
4. Right after launching, schedule a reminder to yourself (`send_later`) for 125 minutes later: "check `longrun.py status`, relaunch unfinished jobs". Reminders survive machine restarts; the background command's completion notice may not.
5. When the background command finishes or the reminder fires: run `python3 $L status --owner "<your thread title>"`. If a job is `STALLED`, launch step 3 again and schedule the next reminder. If `DONE`, the results are in the job's newest `gen/` folder (path in `DONE.json`). If `FAILED` or a chunk says CRASHED, read the log tail in the job's `log/` folder.

**If your background commands die when your turn ends, hold the turn open** (see the next section). Check this once before relying on step 3.

Relaunching is always safe: `run` refuses to start a job that is done, stopped, or held by a live lease, and otherwise resumes from the newest checkpoint that passes verification.

## When background commands die at the end of your turn

Found on 4 December 2026: this differs between threads. In some threads (seen in ones created from about 3 December) a background command is killed as soon as the thread's turn ends, so a chunk launched as in step 3 dies within a minute. In others (tested the same day in an older thread) it keeps running and keeps the machine awake for its full time limit. Nothing in the tool can change this; it is a property of the thread's machine.

How to tell: launch the chunk, end your turn, and look at `status` at your next wake-up. If the job is `STALLED`, its checkpoint stopped a minute or two after your turn ended and the last chunk in `show <job>` is still shown as running, your thread is of the first kind.

What to do then: keep the turn open while the chunk runs.

1. Launch `run` as a background command exactly as in step 3.
2. Then call, in the foreground, again and again:

   ```
   python3 /mnt/project-files/tools/longrun/longrun.py wait <job-id> [<job-id> ...]
   ```

   (Bash `timeout: 600000`.) It blocks for up to 9 minutes, prints a progress line per job every 2 minutes, and exits with **10** while a job is still running (call it again), **11** when an unfinished job has no runner (relaunch step 1, then wait again), **0** when all the jobs are finished. With no job ids, `wait --owner "<your thread title>"` waits for all your running jobs.
3. Do not end the turn until `wait` returns 0 or you have decided to pause the job. A message from the person interrupts nothing: the job keeps running in the background while you answer in the same turn, then go back to `wait`.

The step 4 reminder is still worth setting: if the turn ends anyway (an error, a limit), it is what brings you back to relaunch. All progress up to the last published checkpoint is kept either way.

## The checkpoint contract (what your program must do)

The wrapper sets these environment variables: `LR_CKPT` (a local directory), `LR_DEADLINE` (unix time when the chunk ends), `LR_JOB`, `LR_JOBDIR`. The program runs with the job's `src/` copy as its working directory.

1. **Resume**: at start, if `$LR_CKPT` contains your state file, continue from it. Otherwise start from the beginning.
2. **Checkpoint atomically, every 1 to 10 minutes**: write the state to a temporary name in `$LR_CKPT` (ending in `.tmp`), flush, then `rename` it over the real name. Never modify a checkpoint file in place. Files whose names start with `.` or end in `.tmp`, `.part` or `~` are ignored.
3. **Everything needed to continue, and every result so far, must be in `$LR_CKPT`**. Anything else on the machine is thrown away. Write results as whole files that are replaced, not as appended logs (a resume from an older checkpoint would duplicate lines).
4. **Exit 0 only when the whole job is finished.** Any other exit that the wrapper did not cause counts as a crash. Three crashed chunks in a row with no new checkpoint mark the job `FAILED`.
5. Optional: write one line to `$LR_CKPT/PROGRESS` (also by rename); `status` shows it. Put the step count and a state digest in it.
6. Optional: handle `SIGTERM` by checkpointing and exiting (you get 60 s). Without that you lose at most the work since your last checkpoint.
7. If the checkpoint is **several files that must match**, write a file named `COMMIT` last (by rename). The wrapper publishes only when `COMMIT` is the newest file.

Keep a checkpoint under about 200 MB (the mount's local cache is 1 GB and three generations are kept); compress or store run-length state if it is bigger. If a copy to the mount fails, the wrapper logs `PUBLISH FAILED`, keeps the program running and retries at the next interval, but nothing is durable until a publish succeeds, so watch the checkpoint age in `status` (on 1 December 2026 a job with a 510 MB checkpoint lost its wrapper this way).

C skeleton: `/mnt/project-files/tools/longrun/example/lcg.c`. Python: the wrapper puts `longrun.py` next to your program, so

```python
import longrun
st = longrun.load(default={"n": 0, ...})        # resume, or start fresh
while not finished(st):
    work(st)
    if time_for_checkpoint:
        longrun.save(st, progress="n=%d ..." % st["n"])   # atomic pickle + PROGRESS
```

(`longrun.atomic_write(name, data)` and `longrun.time_left()` also exist; full example in `example/hashchain.py`.)

## What the wrapper does for you

- **Durable checkpoints**: at most every `--publish-every-s` (default 300 s) it freezes `$LR_CKPT`, copies it to a new folder `gen/<number>-<runner>/` and writes `MANIFEST.json` with the size and sha256 of every file last. Nothing is ever overwritten or renamed on the mount. The newest 3 generations are kept.
- **Verified resume**: it restores the newest generation whose files all match their sha256, falling back to older ones (this is what covers a checkpoint whose upload was cut off by a restart). Then it runs your `--verify` command; if that fails, the job does not run. If generations exist but none verifies, it refuses to restart from zero unless you pass `--from-scratch`.
- **No double runs**: a lease file with a heartbeat every 60 s. A lease with no heartbeat for 5 minutes is dead and the job counts as `STALLED`. Starting takes about 20 s because the wrapper waits to see that its claim won. Even if two machines did run the same job, each writes its own generation folders, so they cannot corrupt each other; the loser stops at its next heartbeat.
- **No orphans**: the program is killed if the wrapper dies, even by `kill -9`.
- **Registry**: `python3 $L status` lists every job in the project: `RUNNING`, `STALLED` (not finished and nobody is running it), `DONE`, `FAILED`, `STOPPED`, with progress, checkpoint age and who holds it. `status --stalled` exits 1 if any job needs picking up. `show <job>` prints everything, including the last chunks.

## A good `--verify`

The hash check proves the checkpoint is the one that was written. `--verify` should prove it is a *correct* state. Cheap options, best first: recompute the state from a closed form or an accelerated rule (as in `example/lcg_check.py`); store a digest of the previous checkpoint and replay that last stretch (as in `example/hashchain.py`); check the program's own invariants (tape shape, counters in range). For halt hunts, also record in `PROGRESS` a digest another thread's independent run can be compared with.

## Other commands

```
python3 $L status [--stalled] [--owner TEXT] [--json]
python3 $L show <job>                 # spec, lease, generations, recent chunks
python3 $L wait [<job> ...] [--owner TEXT] [--max-s 540]   # block while jobs run: exit 10 still running, 11 needs relaunch, 0 done
python3 $L fetch <job> <local-dir>    # copy the newest verified checkpoint for inspection
python3 $L stop <job> --why "..."     # stop it and keep it stopped (a running chunk ends within a minute)
python3 $L retry <job>                # clear STOP or FAILED
python3 $L run --stalled [--owner TEXT] --who "<thread>"   # run every job nobody is running
python3 $L init ... --seed-ckpt DIR   # adopt an existing run: DIR's files become checkpoint 0
```

Changing a job's program: `init <job> --force ...` rewrites the spec and source and keeps the checkpoints. Only do this when the checkpoint format is unchanged; otherwise make a new job id.

## Picking up someone else's stalled job

Any thread may continue a `STALLED` job: `run <job> --who "<your thread title>"`. The job's `owner` stays the thread that created it and that thread reports the result. If the owner should not have it continued, it uses `stop`. Don't use `--steal` unless you know the holder is dead.

## Rules of thumb

- Never keep the only copy of a run's state under `/tmp` or in the repo checkout.
- Never rewrite a file on the mount more often than every 30 s; it may never upload. Let the wrapper do the writing.
- Don't run long jobs with `nohup`: they die silently when the thread goes idle.
- Don't post a reply to the person for every chunk. Update your checklist, and reply when the job finishes, fails, or finds something.
- A finished job's folder is the record of the run. Don't delete it; copy what the repo needs (small result files only) into your machine's folder there.

## When storage is full

Measured on 2 December 2026: the project folder has a 10 GB limit. Over the limit, **new files and edits under `/mnt/project-files/` are silently dropped**. They look written on the machine that wrote them (reads, `ls` and `fsync` all succeed) and never reach the server; only folder creation and deletes go through. No machine can tell from its own view whether its writes arrived. That night 19 running jobs pruned their last real checkpoints while "publishing" new ones that did not exist.

What the tool does about it now:

- **Confirmed generations.** A generation counts as confirmed only when a second machine was involved: another machine wrote it and we can read it, or another machine left a `SEEN` note in it. Every running wrapper, every `status` call and the watchdog leave these notes for generations written elsewhere. Pruning never deletes the newest confirmed generation, so a job keeps one extra generation while its own are unconfirmed.
- **Local copy.** Each chunk keeps its last published checkpoint on the machine's own disk (`/var/tmp/longrun/<job>/<chunk>/last/`), and the two newest earlier chunks are kept. On relaunch the wrapper restores from the mount or from that local copy, whichever is newer and verifies. So a relaunch **on the same machine** survives a lying mount; a machine restart does not.
- **Loud.** `status` prints the measured storage use and, when run from a machine other than the writer's, lists jobs whose newest generation folders are empty on the server (`NOT SAVED ON THE SERVER`). It shows per job whether the newest checkpoint is confirmed. A wrapper logs `WARNING: NOT CONFIRMED SAVED` when storage was measured full or nothing was confirmed for 3 hours. `status --usage` measures the folder (about 90 s); the watchdog does this every 2 hours.

What you do:

- If `status` says storage is over about 85%, free space before starting anything. Deleting project files needs the person's OK; say what is superseded and ask.
- If it says FULL or `NOT SAVED ON THE SERVER`: keep the machines that run jobs awake (always a background chunk running), relaunch only on the same machine, and write nothing important to the mount until space is freed. Your notes and result files are being dropped too.
- Keep checkpoints small and stop or finish jobs you no longer need: every unfinished job holds three or four generations. When a job is superseded, say so in its `stop --why` so its generations can be cleaned up.

## Watchdog

The thread "Make long runs survive server restarts" runs a scheduled check every 2 hours (at :47 past even hours, UTC). It measures storage use, lists stalled jobs and jobs whose checkpoints are not arriving on the server, and messages the owner thread to relaunch any whose last checkpoint is over 20 minutes old. This is a safety net; your own reminder (step 4) is still the main mechanism.

## Jobs that wait for input

`status` warns when a RUNNING job has published no checkpoint for 30 minutes, because the usual cause is a program that saves less often than a chunk lasts and so repeats the same stretch forever. If your job legitimately sleeps (for example a checker waiting for another job's next checkpoint), say so: create it with `init --idle-ok` (or add `"idle_ok": true` to its `job.json`), or start its `PROGRESS` line with `waiting`. The watchdog ignores such jobs.

## Triage (lambda per hunt)

`tools/triage/triage.py` recomputes the 4 Dec compute triage every day at 05:23 UTC (expected halts per core-day per
hunt, caps, hunts recommended but never started) and messages owners of flagged jobs. If you own a halt hunt, keep its
entry in `tools/triage/hunts.json` up to date (cap, hazard estimate); see `tools/triage/README.md`.
