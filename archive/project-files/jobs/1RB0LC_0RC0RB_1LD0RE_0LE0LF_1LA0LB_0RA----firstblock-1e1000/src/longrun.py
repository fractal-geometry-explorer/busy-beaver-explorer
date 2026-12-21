#!/usr/bin/env python3
"""longrun: restart-proof long computations on the project's thread machines.

Instructions for threads: /mnt/project-files/notes/long-runs.md

A job lives in /mnt/project-files/jobs/<job>/ and is self-contained (spec, source, checkpoints),
so any thread's machine can continue it.  `longrun.py run <job>` does one chunk:

  lease -> copy source to local disk -> build -> restore newest checkpoint whose hashes verify
  -> optional verify command -> run the program -> publish each new checkpoint as a new
  generation (files first, MANIFEST.json with sha256 last) -> stop the program at the chunk
  deadline -> final publish -> release lease.

Program contract: resume from the files in $LR_CKPT if there are any; write new state into
$LR_CKPT atomically (write a temp name, then rename); exit 0 only when the whole job is finished.

Standard library only.
"""
import argparse, ctypes, fcntl, glob, hashlib, json, os, re, shlex, shutil, signal, socket
import subprocess, sys, time, uuid

ROOT = os.environ.get("LONGRUN_ROOT", "/mnt/project-files/jobs/")
LOCAL = os.environ.get("LONGRUN_LOCAL", "/var/tmp/longrun/")
TOOL = os.path.abspath(__file__)

DEFAULTS = dict(
    chunk_s=6600,          # one chunk; fits the 2-hour limit on background commands with margin
    publish_every_s=300,   # at most one durable checkpoint generation per this many seconds
    poll_s=10,             # how often the wrapper looks at the program and at $LR_CKPT
    keep=3,                # checkpoint generations kept
    lease_ttl_s=300,       # a lease with no heartbeat for this long is dead: the job is stalled
    heartbeat_s=60,
    settle_s=20,           # wait after claiming a lease before trusting it (mount write-back + dir cache)
    grace_s=60,            # SIGTERM -> SIGKILL grace at the deadline
)
IGNORE = re.compile(r"(^\.|\.tmp$|\.part$|~$)")


def now():
    return time.time()


def utc(t=None):
    return time.strftime("%Y-%m-%d %H:%M:%SZ", time.gmtime(t if t is not None else now()))


def stamp(t=None):
    return time.strftime("%Y%m%dT%H%M%SZ", time.gmtime(t if t is not None else now()))


def boot_id():
    if os.environ.get("LONGRUN_BOOT"):          # tests only
        return os.environ["LONGRUN_BOOT"]
    try:
        return open("/proc/sys/kernel/random/boot_id").read().strip()
    except OSError:
        return socket.gethostname()


MYBOOT = boot_id()[:8]
USAGE_FILE = "_usage.json"
QUOTA_GB = float(os.environ.get("LONGRUN_QUOTA_GB", "10"))


def holder_boot(h):
    m = re.search(r"boot=(\w+)", h or "")
    return m.group(1) if m else None


def read_json(path, tries=3):
    """Read a small JSON file from the mount; None if absent or unreadable after retries."""
    for i in range(tries):
        try:
            with open(path) as f:
                return json.load(f)
        except FileNotFoundError:
            return None
        except (ValueError, OSError):
            time.sleep(1.5)
    return None


def write_json(path, obj):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())


def sha_file(path, copy_to=None):
    h = hashlib.sha256()
    out = open(copy_to, "wb") if copy_to else None
    n = 0
    try:
        with open(path, "rb") as f:
            while True:
                b = f.read(1 << 22)
                if not b:
                    break
                h.update(b)
                n += len(b)
                if out:
                    out.write(b)
        if out:
            out.flush()
            os.fsync(out.fileno())
    finally:
        if out:
            out.close()
    return h.hexdigest(), n


def walk_ckpt(d):
    """Relative paths of checkpoint files under d (temp and dot names are not part of a checkpoint)."""
    res = []
    for base, dirs, files in os.walk(d):
        dirs[:] = sorted(x for x in dirs if not IGNORE.search(x))
        for fn in sorted(files):
            if IGNORE.search(fn):
                continue
            res.append(os.path.relpath(os.path.join(base, fn), d))
    return res


class Job:
    def __init__(self, jid):
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", jid):
            sys.exit("bad job id %r (letters, digits, . _ -)" % jid)
        self.id = jid
        self.dir = os.path.join(ROOT, jid) + "/"
        self.spec_path = self.dir + "job.json"

    def spec(self):
        s = read_json(self.spec_path)
        if s is None:
            sys.exit("no such job: %s (no %s)" % (self.id, self.spec_path))
        for k, v in DEFAULTS.items():
            s.setdefault(k, v)
        return s

    # ---- generations -------------------------------------------------------------------
    def gens(self):
        """All generation dirs that have a readable manifest, newest first: [(seq, name, manifest)]."""
        res = []
        try:
            names = os.listdir(self.dir + "gen")
        except FileNotFoundError:
            return res
        for n in names:
            m = re.fullmatch(r"(\d{8})-[0-9a-f]{8}", n)
            if not m:
                continue
            man = read_json(self.dir + "gen/" + n + "/MANIFEST.json", tries=1)
            if man is None:
                continue
            res.append((int(m.group(1)), n, man))
        res.sort(key=lambda x: (x[0], x[2].get("t", 0)), reverse=True)
        return res

    # A machine cannot tell whether its own writes reached the server (a refused upload still looks
    # written locally). A generation counts as CONFIRMED only when a different machine was involved:
    # it was written elsewhere and we can read it, or another machine left a SEEN note in it.
    def sizes_ok(self, name, man):
        try:
            return all(os.stat(self.dir + "gen/" + name + "/" + rel).st_size == meta["size"]
                       for rel, meta in man["files"].items())
        except OSError:
            return False

    def confirmed(self, name, man):
        if holder_boot(man.get("holder")) not in (None, MYBOOT):
            return self.sizes_ok(name, man)
        seen = read_json(self.dir + "gen/" + name + "/SEEN", tries=1)
        return bool(seen and seen.get("boot") not in (None, MYBOOT))

    def newest_confirmed(self):
        for seq, name, man in self.gens():
            if self.confirmed(name, man):
                return seq, name, man
        return None

    def confirm_for_others(self):
        """Run on any machine: leave a SEEN note in generations written by other machines that are
        really here, and report generations of other machines that arrived empty or short.
        Returns (n_confirmed_now, [problem strings])."""
        done, bad = 0, []
        gens = self.gens()
        with_man = set(n for _, n, _ in gens)
        for seq, name, man in gens[:2]:
            if holder_boot(man.get("holder")) in (None, MYBOOT):
                continue
            g = self.dir + "gen/" + name + "/"
            if not self.sizes_ok(name, man):
                if now() - man.get("t", now()) > 180:
                    bad.append("%s: generation %s has a manifest but its files are missing or short on the server" % (self.id, name))
                continue
            if os.path.exists(g + "SEEN"):
                continue
            try:
                write_json(g + "SEEN", dict(boot=MYBOOT, utc=utc(), t=now()))
                done += 1
            except OSError:
                pass
        dirs = self.gen_dirs()
        newest_seq = int(dirs[-1][:8]) if dirs else -1
        empty = []
        for n in dirs:
            if n in with_man or int(n[:8]) < newest_seq - 3:
                continue
            try:
                age = now() - os.stat(self.dir + "gen/" + n).st_mtime
            except OSError:
                continue
            if age > 180:
                empty.append(n)
        le = self.lease()
        if empty and not (le and holder_boot(le.get("holder")) == MYBOOT):
            good_newer = [n for _, n, _ in gens if n > max(empty)]
            if not good_newer:
                bad.append("%s: the newest %d generation folder(s) are EMPTY on the server (%s): this job's checkpoints are "
                           "not being saved%s" % (self.id, len(empty), empty[-1],
                                                  "" if gens else ", and NO good checkpoint is left"))
        return done, bad

    def gen_dirs(self):
        try:
            return sorted(n for n in os.listdir(self.dir + "gen") if re.fullmatch(r"\d{8}-[0-9a-f]{8}", n))
        except FileNotFoundError:
            return []

    def local_copies(self, exclude=None):
        """Checkpoints kept on this machine's own disk by earlier chunks: [(seq, dir, manifest)], newest first."""
        res = []
        for d in glob.glob(os.path.join(LOCAL, self.id, "*", "last")):
            if exclude and os.path.abspath(d).startswith(os.path.abspath(exclude)):
                continue
            man = read_json(d + ".json", tries=1)
            if man and "files" in man:
                res.append((man.get("seq", -1), d + "/", man))
        res.sort(key=lambda x: (x[0], x[2].get("t", 0)), reverse=True)
        return res

    def legacy_local(self, exclude=None):
        """Local snapshots left by chunks of the older tool (no manifest), newest chunk first."""
        res = []
        for d in sorted(glob.glob(os.path.join(LOCAL, self.id, "*", "snap")), reverse=True):
            if exclude and os.path.abspath(d).startswith(os.path.abspath(exclude)):
                continue
            if not os.path.exists(os.path.dirname(d) + "/last.json") and walk_ckpt(d):
                res.append(d + "/")
        return res

    def restore(self, dest, log, exclude_local=None, use_local=True):
        """Copy the newest checkpoint whose files all match their sha256 into dest: a generation on the
        mount, or a copy an earlier chunk left on this machine's disk (that is what saves a job when the
        mount silently dropped its writes). Returns (seq, manifest), (None, None) if the job has no
        generations at all, and raises if generations exist but none verifies."""
        all_dirs = self.gen_dirs()
        tried = 0
        cands = [(seq, 0, self.dir + "gen/" + name + "/", name, man) for seq, name, man in self.gens()]
        if use_local:
            cands += [(seq, 1, d, "local copy " + d, man) for seq, d, man in self.local_copies(exclude_local)]
        cands.sort(key=lambda c: (c[0], c[1]), reverse=True)      # newest first; on a tie the local copy
        for seq, is_local, gdir, name, man in cands:
            tried += 1
            if os.path.isdir(dest):
                shutil.rmtree(dest)
            os.makedirs(dest)
            ok = True
            for rel, meta in man["files"].items():
                src = gdir + rel
                dst = os.path.join(dest, rel)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                try:
                    h, n = sha_file(src, copy_to=dst)
                except OSError as e:
                    log("generation %s: cannot read %s (%s)" % (name, rel, e))
                    ok = False
                    break
                if h != meta["sha256"] or n != meta["size"]:
                    log("generation %s: %s FAILS its sha256 (size %d, expected %d)" % (name, rel, n, meta["size"]))
                    ok = False
                    break
            if ok:
                log("restored generation %s (%d files, %d bytes, sha256 verified), progress: %s"
                    % (name, len(man["files"]), sum(m["size"] for m in man["files"].values()), man.get("progress", "")))
                if is_local:
                    log("NOTE: that checkpoint came from this machine's disk, not from the mount: the mount has "
                        "nothing as new. If this keeps happening, project storage is probably full.")
                return seq, man
            log("generation %s rejected, trying the one before" % name)
        if use_local:
            for d in self.legacy_local(exclude_local):
                if os.path.isdir(dest):
                    shutil.rmtree(dest)
                shutil.copytree(d, dest)
                seq = max([int(n[:8]) for n in all_dirs] + [-1])
                log("NO verifiable generation on the mount; using the unhashed local snapshot %s left by an earlier "
                    "chunk on this machine (the --verify command must vouch for it)" % d)
                return seq, dict(files={}, progress="", run_s=0.0, legacy_local=True)
        if os.path.isdir(dest):
            shutil.rmtree(dest)
        os.makedirs(dest)
        if all_dirs:
            raise RuntimeError("job %s has %d generation dirs (%d with manifests) but none verifies; "
                               "refusing to restart from zero. Inspect %sgen/ (the mount may be lagging: "
                               "retry in a minute), or pass --from-scratch." % (self.id, len(all_dirs), tried, self.dir))
        return None, None

    def prune(self, keep, protect=()):
        gens = self.gens()
        valid = [n for _, n, _ in gens]
        keepers = set(valid[:keep]) | set(protect)
        nc = self.newest_confirmed()
        if nc:
            keepers.add(nc[1])       # the newest one another machine has confirmed is never pruned
        newest_seq = gens[0][0] if gens else -1
        for n in self.gen_dirs():
            if n in keepers:
                continue
            seq = int(n[:8])
            if n in valid or seq < newest_seq - keep:   # old valid ones, and old half-written ones
                shutil.rmtree(self.dir + "gen/" + n, ignore_errors=True)

    # ---- lease ---------------------------------------------------------------------------
    def lease(self):
        return read_json(self.dir + "lease.json")

    def state(self, spec=None):
        spec = spec or self.spec()
        if os.path.exists(self.dir + "DONE.json"):
            return "done"
        if os.path.exists(self.dir + "FAILED.json"):
            return "failed"
        if os.path.exists(self.dir + "STOP"):
            return "stopped"
        le = self.lease()
        if le and le.get("token") and now() - le.get("hb", 0) < spec["lease_ttl_s"]:
            return "running"
        return "stalled" if (le or self.gen_dirs() or glob.glob(self.dir + "chunks/*")) else "new"


def set_pdeathsig():
    # the program dies with the wrapper, so a killed wrapper never leaves an orphan computing
    try:
        ctypes.CDLL("libc.so.6", use_errno=True).prctl(1, signal.SIGKILL)
    except Exception:
        pass
    os.setsid()


class Runner:
    def __init__(self, job, args):
        self.job = job
        self.args = args
        self.spec = job.spec()
        if args.chunk_s:
            self.spec["chunk_s"] = args.chunk_s
        if args.publish_every_s is not None:
            self.spec["publish_every_s"] = args.publish_every_s
        self.token = uuid.uuid4().hex
        self.holder = "%s boot=%s pid=%d" % (args.who or os.environ.get("LONGRUN_WHO", "?"), boot_id()[:8], os.getpid())
        self.t0 = now()
        self.jlocal = os.path.join(LOCAL, job.id) + "/"
        self.work = self.jlocal + "%s-%s/" % (stamp(self.t0), self.token[:8])   # fresh dir per chunk
        self.deadline = self.t0 + self.spec["chunk_s"]
        self.chunk_id = "%s-%s" % (stamp(self.t0), self.token[:8])
        self.chunk_path = job.dir + "chunks/" + self.chunk_id + ".json"
        self.proc = None
        self.term = False
        self.seq = -1
        self.base_run_s = 0.0
        self.last_sig = None
        self.last_pub = 0.0
        self.have_lease = False
        self.loglines = []

    def log(self, msg):
        line = "[%s %s] %s" % (utc(), self.job.id, msg)
        print(line, flush=True)
        self.loglines.append(line)

    # ---- lease ---------------------------------------------------------------------------
    def lease_obj(self):
        return dict(token=self.token, holder=self.holder, hb=now(), since=self.t0, since_utc=utc(self.t0),
                    hb_utc=utc(), chunk=self.chunk_id, deadline_utc=utc(self.deadline))

    def acquire(self):
        j, sp = self.job, self.spec
        os.makedirs(LOCAL, exist_ok=True)
        self.lockf = open(os.path.join(LOCAL, j.id + ".lock"), "w")
        try:
            fcntl.flock(self.lockf, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            self.log("already running on this machine (local lock held); not starting a second copy")
            return False
        self.kill_leftover()
        le = j.lease()
        if le and le.get("token") and now() - le.get("hb", 0) < sp["lease_ttl_s"] and not self.args.steal:
            self.log("lease is held by [%s], heartbeat %.0f s ago (ttl %d s); not starting. "
                     % (le.get("holder"), now() - le.get("hb", 0), sp["lease_ttl_s"]))
            return False
        if le and le.get("token"):
            self.log("taking over stale lease of [%s] (last heartbeat %s)" % (le.get("holder"), le.get("hb_utc")))
        write_json(j.dir + "lease.json", self.lease_obj())
        time.sleep(self.args.settle_s if self.args.settle_s is not None else sp["settle_s"])
        le = j.lease()
        if not le or le.get("token") != self.token:
            self.log("lost the lease race to [%s]; not starting" % (le or {}).get("holder"))
            return False
        self.have_lease = True
        self.last_hb = now()
        return True

    def kill_leftover(self):
        """We hold the local lock, so any earlier wrapper on this machine is dead: kill its program if it survived."""
        try:
            pgid = int(open(os.path.join(LOCAL, self.job.id + ".pgid")).read())
            os.killpg(pgid, signal.SIGKILL)
            self.log("killed a leftover program (process group %d) from an earlier wrapper" % pgid)
            time.sleep(1)
        except (OSError, ValueError):
            pass

    def guard(self):
        """A tiny side process that kills the program's process group if this wrapper dies, even by SIGKILL."""
        r, w = os.pipe()
        pgid = self.proc.pid
        if os.fork() == 0:
            try:
                os.close(w)
                os.setsid()
                signal.signal(signal.SIGTERM, signal.SIG_IGN)
                signal.signal(signal.SIGHUP, signal.SIG_IGN)
                signal.signal(signal.SIGINT, signal.SIG_IGN)
                while True:
                    try:
                        if os.read(r, 1) == b"":
                            break
                    except InterruptedError:
                        continue
                try:
                    os.killpg(pgid, signal.SIGKILL)
                except OSError:
                    pass
            finally:
                os._exit(0)
        os.close(r)
        self.guard_fd = w          # held open for the wrapper's lifetime

    def heartbeat(self):
        """Refresh the lease. False if another runner now holds it."""
        le = self.job.lease()
        if le and le.get("token") and le["token"] != self.token:
            self.log("lease was taken by [%s]; stopping this copy" % le.get("holder"))
            self.have_lease = False
            return False
        write_json(self.job.dir + "lease.json", self.lease_obj())
        self.last_hb = now()
        return True

    def release(self):
        if self.have_lease:
            le = self.job.lease()
            if le and le.get("token") == self.token:
                write_json(self.job.dir + "lease.json", dict(token=None, released_by=self.holder, released_utc=utc(), hb=0))
            self.have_lease = False

    # ---- checkpoints ---------------------------------------------------------------------
    def ckpt_sig(self):
        d = self.work + "ckpt"
        sig = []
        for rel in walk_ckpt(d):
            try:
                st = os.stat(os.path.join(d, rel))
            except FileNotFoundError:
                return None
            sig.append((rel, st.st_ino, st.st_size, st.st_mtime_ns))
        return tuple(sig)

    def publish(self, final=False):
        """Publish, surviving a failed copy (full cache or disk, mount hiccup): log it, drop the partial
        generation and try again at the next interval. The program keeps running meanwhile."""
        try:
            return self._publish(final)
        except OSError as e:
            self.pub_fail = getattr(self, "pub_fail", 0) + 1
            self.log("PUBLISH FAILED (%d in a row): %s. Checkpoint stays local; retrying in %d s. "
                     "If this repeats, the checkpoint is probably too big for the mount (keep it under ~200 MB)."
                     % (self.pub_fail, e, self.spec["publish_every_s"]))
            try:
                for g in glob.glob(self.job.dir + "gen/*-" + self.token[:8] + "/"):
                    if not os.path.exists(g + "MANIFEST.json"):
                        shutil.rmtree(g, ignore_errors=True)
            except OSError:
                pass
            self.last_pub = now()
            self.save_log_tail()
            return False

    def _publish(self, final=False):
        """Publish $LR_CKPT as a new generation if it changed and is consistent. True if published."""
        d = self.work + "ckpt"
        sig = self.ckpt_sig()
        if not sig or sig == self.last_sig:
            return False
        if any(rel == "COMMIT" for rel, *_ in sig):
            tc = [s[3] for s in sig if s[0] == "COMMIT"][0]
            if any(s[3] > tc for s in sig):
                if final:
                    self.log("checkpoint files are newer than COMMIT (half-written checkpoint); not publishing it")
                return False      # program is in the middle of writing a multi-file checkpoint
        snap = self.work + "snap"
        shutil.rmtree(snap, ignore_errors=True)
        os.makedirs(snap)
        for rel, *_ in sig:       # freeze: hardlinks keep the exact inodes even if the program renames new files in
            os.makedirs(os.path.dirname(os.path.join(snap, rel)), exist_ok=True)
            os.link(os.path.join(d, rel), os.path.join(snap, rel))
        if self.ckpt_sig() != sig:
            return False          # changed while freezing; next poll
        le = self.job.lease()      # fencing: never publish once another runner holds the lease
        if le and le.get("token") and le["token"] != self.token:
            self.log("lease was taken by [%s]; not publishing" % le.get("holder"))
            self.have_lease = False
            self.stop_child("lost lease")
            return False
        seq = self.seq + 1
        name = "%08d-%s" % (seq, self.token[:8])
        gdir = self.job.dir + "gen/" + name + "/"
        files = {}
        t = now()
        for rel, *_ in sig:
            dst = gdir + rel
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            h, n = sha_file(os.path.join(snap, rel), copy_to=dst)
            files[rel] = dict(sha256=h, size=n)
        st2 = [(rel, os.stat(os.path.join(snap, rel)).st_size, os.stat(os.path.join(snap, rel)).st_mtime_ns) for rel, *_ in sig]
        if st2 != [(s[0], s[2], s[3]) for s in sig]:
            self.log("checkpoint file was modified in place during the copy (the program must write-then-rename); skipped")
            shutil.rmtree(gdir, ignore_errors=True)
            return False
        progress = ""
        if "PROGRESS" in files:
            try:
                progress = open(os.path.join(snap, "PROGRESS")).readline().strip()[:300]
            except OSError:
                pass
        man = dict(job=self.job.id, seq=seq, t=now(), utc=utc(), files=files, progress=progress,
                   run_s=round(self.base_run_s + (now() - self.t_launch), 1), chunk=self.chunk_id, holder=self.holder)
        write_json(gdir + "MANIFEST.json", man)        # written last: a generation without it does not exist
        try:                                             # same checkpoint, kept on this machine's own disk
            shutil.rmtree(self.work + "last", ignore_errors=True)
            if os.path.exists(self.work + "last.json"):
                os.remove(self.work + "last.json")
            os.rename(snap, self.work + "last")
            write_json(self.work + "last.json", man)
        except OSError as e:
            self.log("could not keep the local copy of this checkpoint: %s" % e)
        self.seq = seq
        self.last_sig = sig
        self.last_pub = now()
        self.last_progress = progress
        self.gens_published += 1
        self.pub_fail = 0
        self.log("published generation %s (%d bytes in %.1f s)%s"
                 % (name, sum(f["size"] for f in files.values()), now() - t, ": " + progress if progress else ""))
        self.save_log_tail()
        self.job.prune(self.spec["keep"], protect=(name,))
        self.after_publish()
        return True

    def after_publish(self):
        """Help other machines (SEEN notes), and say loudly when nobody can vouch for our own checkpoints."""
        try:
            probs = []
            for j in all_jobs():
                if j.id == self.job.id or os.path.exists(j.dir + "DONE.json") or os.path.exists(j.dir + "STOP"):
                    continue
                le = j.lease()
                if le and le.get("token") and holder_boot(le.get("holder")) != MYBOOT and now() - le.get("hb", 0) < 900:
                    probs += j.confirm_for_others()[1]
            if probs and now() - getattr(self, "last_peer_warn", 0) > 1800:
                self.last_peer_warn = now()
                self.log("WARNING: checkpoints of other machines' jobs are not arriving on the server (%d jobs, e.g. %s). "
                         "Project storage is probably full; ours may not be saved either." % (len(probs), probs[0]))
            nc = self.job.newest_confirmed()
            u = read_usage()
            full = bool(u and now() - u.get("t", 0) < 4 * 3600 and u.get("gb", 0) >= 0.97 * QUOTA_GB)
            since = now() - (nc[2].get("t", 0) if nc else self.t0)
            if full or since > 3 * 3600:
                self.log("WARNING: NOT CONFIRMED SAVED. %s%s Until another machine confirms a generation, a restart of this "
                         "machine can lose the run back to that point (a local copy is kept in %s)."
                         % ("No generation of this job has been confirmed by another machine since this chunk began."
                            if not nc else "Newest generation confirmed by another machine: %s, %d min ago." % (nc[1], since // 60),
                            " Project storage was measured at %.2f GB of %.0f GB: FULL, new files are dropped." % (u["gb"], QUOTA_GB)
                            if full else "", self.jlocal))
                self.save_log_tail()
        except Exception as e:                           # never let the courtesy pass hurt the run
            self.log("after_publish: %r" % e)

    def save_log_tail(self):
        try:
            p = self.work + "log.txt"
            with open(p, "rb") as f:
                f.seek(0, 2)
                size = f.tell()
                f.seek(max(0, size - 65536))
                tail = f.read()
            os.makedirs(self.job.dir + "log", exist_ok=True)
            with open(self.job.dir + "log/" + self.chunk_id + ".tail.txt", "wb") as f:
                f.write(("\n".join(self.loglines) + "\n--- program output (last 64 KB) ---\n").encode())
                f.write(tail)
            logs = sorted(glob.glob(self.job.dir + "log/*.tail.txt"))
            for old in logs[:-20]:
                os.remove(old)
        except OSError:
            pass

    # ---- the chunk -----------------------------------------------------------------------
    def stop_child(self, why):
        if self.proc and self.proc.poll() is None:
            self.log("stopping the program (%s): SIGTERM, then SIGKILL after %d s" % (why, self.spec["grace_s"]))
            self.stopped_by_us = why
            try:
                os.killpg(self.proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            t = now()
            while self.proc.poll() is None and now() - t < self.spec["grace_s"]:
                time.sleep(0.5)
            if self.proc.poll() is None:
                try:
                    os.killpg(self.proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                self.proc.wait()

    def write_chunk(self, status, **kw):
        rec = dict(job=self.job.id, chunk=self.chunk_id, holder=self.holder, start_utc=utc(self.t0), status=status,
                   seq_start=self.seq_start, seq_end=self.seq, updated_utc=utc(),
                   progress=getattr(self, "last_progress", ""))
        rec.update(kw)
        write_json(self.chunk_path, rec)

    def run(self):
        j, sp = self.job, self.spec
        st = j.state(sp)
        if st in ("done", "failed", "stopped"):
            self.log("job is %s; nothing to run%s" % (st, "" if st == "done" else " (see `longrun.py show %s`)" % j.id))
            return 0 if st == "done" else 3
        if not self.acquire():
            return 4
        self.seq_start = None
        self.gens_published = 0
        self.stopped_by_us = None
        signal.signal(signal.SIGTERM, self.on_term)
        signal.signal(signal.SIGINT, self.on_term)
        signal.signal(signal.SIGHUP, self.on_term)
        try:
            return self.run_locked()
        finally:
            self.stop_child("wrapper exiting")
            self.release()

    def on_term(self, *a):
        self.term = True

    def crash_streak(self):
        recs = []
        for p in sorted(glob.glob(self.job.dir + "chunks/*.json"))[-3:]:
            r = read_json(p, tries=1)
            if r:
                recs.append(r)
        return len(recs) == 3 and all(r.get("status") == "crashed" and r.get("seq_end") == r.get("seq_start") for r in recs)

    def run_locked(self):
        j, sp = self.job, self.spec
        if self.crash_streak():
            write_json(j.dir + "FAILED.json", dict(utc=utc(), why="3 chunks in a row crashed without a new checkpoint",
                                                   see=j.dir + "log/"))
            self.log("FAILED: 3 chunks in a row crashed without a new checkpoint. Fix the job, then `longrun.py retry %s`." % j.id)
            return 3
        # local working copy
        os.makedirs(self.work)
        u = read_usage()
        if not u or now() - u.get("t", 0) > 5400:          # nobody measured project storage lately: do it, off to the side
            import threading
            threading.Thread(target=measure_usage_once, daemon=True).start()
        elif u.get("gb", 0) >= 0.97 * QUOTA_GB:
            self.log("WARNING: project storage was measured at %.2f GB of %.0f GB. When it is full, new files are silently "
                     "dropped: checkpoints will NOT be saved until space is freed." % (u["gb"], QUOTA_GB))
        for old in sorted(d for d in glob.glob(self.jlocal + "*/") if os.path.abspath(d) != os.path.abspath(self.work))[:-2]:
            shutil.rmtree(old, ignore_errors=True)         # keep the two newest earlier chunks: their local
                                                           # checkpoint may be the only real copy
        shutil.copytree(j.dir + "src", self.work + "src")
        shutil.copy(TOOL, self.work + "src/longrun.py") if not os.path.exists(self.work + "src/longrun.py") else None
        env = dict(os.environ, LR_JOB=j.id, LR_CKPT=self.work + "ckpt", LR_DEADLINE=str(int(self.deadline)),
                   LR_JOBDIR=j.dir, PYTHONUNBUFFERED="1")
        logf = open(self.work + "log.txt", "ab")
        if sp.get("build"):
            self.log("build: %s" % sp["build"])
            r = subprocess.run(sp["build"], shell=True, cwd=self.work + "src", env=env, stdout=logf, stderr=subprocess.STDOUT)
            if r.returncode != 0:
                self.seq_start = self.seq
                self.save_log_tail()
                self.write_chunk("crashed", rc=r.returncode, why="build failed")
                self.log("build FAILED (rc %d); see %slog/%s.tail.txt" % (r.returncode, j.dir, self.chunk_id))
                return 2
        # restore + verify
        if self.args.from_scratch:
            os.makedirs(self.work + "ckpt")
            self.log("--from-scratch: ignoring existing generations")
            gens = j.gens()
            self.seq = gens[0][0] if gens else -1
        else:
            seq, man = j.restore(self.work + "ckpt", self.log, exclude_local=self.work)
            if seq is None:
                self.log("no checkpoint yet: starting from the beginning")
            else:
                self.seq = seq
                self.base_run_s = man.get("run_s", 0.0)
                self.last_progress = man.get("progress", "")
                if sp.get("verify"):
                    self.log("verify: %s" % sp["verify"])
                    r = subprocess.run(sp["verify"], shell=True, cwd=self.work + "src", env=env, stdout=logf, stderr=subprocess.STDOUT)
                    if r.returncode != 0:
                        self.seq_start = self.seq
                        self.save_log_tail()
                        self.write_chunk("crashed", rc=r.returncode, why="verify command rejected the restored checkpoint")
                        self.log("VERIFY FAILED (rc %d) on generation seq %d; not running. See %slog/%s.tail.txt"
                                 % (r.returncode, seq, j.dir, self.chunk_id))
                        return 2
                    self.log("verify passed")
        self.seq_start = self.seq
        self.last_sig = self.ckpt_sig() or None
        self.last_pub = now()
        # launch
        self.t_launch = now()
        self.log("run: %s   (chunk ends %s, %d s)" % (sp["run"], utc(self.deadline), self.deadline - now()))
        self.proc = subprocess.Popen(sp["run"], shell=True, cwd=self.work + "src", env=env, stdout=logf,
                                     stderr=subprocess.STDOUT, preexec_fn=set_pdeathsig)
        with open(os.path.join(LOCAL, j.id + ".pgid"), "w") as f:
            f.write(str(self.proc.pid))
        self.guard()
        self.write_chunk("running")
        status = None
        while True:
            rc = self.proc.poll()
            if rc is not None:
                break
            if self.term:
                self.stop_child("wrapper got a termination signal")
                status = "killed"
                break
            if now() >= self.deadline:
                self.stop_child("chunk deadline")
                status = "deadline"
                break
            if os.path.exists(j.dir + "STOP"):
                self.stop_child("STOP file")
                status = "stopped"
                break
            if now() - self.last_hb >= sp["heartbeat_s"]:
                if not self.heartbeat():
                    self.stop_child("lost lease")
                    status = "lost-lease"
                    break
            if now() - self.last_pub >= sp["publish_every_s"]:
                self.publish()
            time.sleep(min(sp["poll_s"], max(0.2, self.deadline - now())))
        rc = self.proc.wait()
        logf.flush()
        if status is None:
            status = "done" if rc == 0 else "crashed"
        if status != "lost-lease":
            self.publish(final=True)
        self.save_log_tail()
        if status == "done":
            gens = j.gens()
            if self.ckpt_sig() and self.last_sig != self.ckpt_sig():
                status = "crashed"
                self.log("program exited 0 but its final checkpoint could not be published; treating as not done")
            else:
                write_json(j.dir + "DONE.json", dict(utc=utc(), final_generation=gens[0][1] if gens else None,
                                                     progress=getattr(self, "last_progress", ""),
                                                     run_s=round(self.base_run_s + now() - self.t_launch, 1)))
                self.log("JOB DONE. Result files: %sgen/%s/" % (j.dir, gens[0][1] if gens else "(none)"))
        self.write_chunk(status, rc=rc, end_utc=utc(), ran_s=round(now() - self.t_launch, 1))
        if status == "crashed":
            self.log("program exited with rc %d on its own: CRASHED. Log tail: %slog/%s.tail.txt" % (rc, j.dir, self.chunk_id))
            return 2
        if status == "done":
            return 0
        self.log("chunk ended (%s); job not finished. Relaunch `longrun.py run %s` to continue." % (status, j.id))
        return {"deadline": 10, "killed": 10, "stopped": 3, "lost-lease": 4}[status]


# ---- commands ----------------------------------------------------------------------------
def cmd_init(a):
    j = Job(a.job)
    if os.path.exists(j.spec_path) and not a.force:
        sys.exit("job %s already exists (%s); use another id or --force to rewrite its spec and source" % (j.id, j.dir))
    os.makedirs(j.dir + "src", exist_ok=True)
    for s in a.src or []:
        if os.path.isdir(s):
            shutil.copytree(s, j.dir + "src", dirs_exist_ok=True)
        else:
            shutil.copy(s, j.dir + "src/")
    spec = dict(id=j.id, title=a.title, machine=a.machine or "", owner=a.owner, created_utc=utc(),
                build=a.build or "", run=a.run, verify=a.verify or "")
    for k in ("chunk_s", "publish_every_s", "keep", "lease_ttl_s"):
        if getattr(a, k) is not None:
            spec[k] = getattr(a, k)
    if a.idle_ok:
        spec["idle_ok"] = True
    write_json(j.spec_path, spec)
    if a.seed_ckpt:
        files = {}
        name = "%08d-%s" % (0, uuid.uuid4().hex[:8])
        for rel in walk_ckpt(a.seed_ckpt):
            dst = j.dir + "gen/" + name + "/" + rel
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            h, n = sha_file(os.path.join(a.seed_ckpt, rel), copy_to=dst)
            files[rel] = dict(sha256=h, size=n)
        write_json(j.dir + "gen/" + name + "/MANIFEST.json",
                   dict(job=j.id, seq=0, t=now(), utc=utc(), files=files, progress="seeded from " + a.seed_ckpt, run_s=0, holder="init"))
        print("seeded generation %s with %d files" % (name, len(files)))
    print("created job %s in %s" % (j.id, j.dir))
    print("run one chunk with:  python3 %s run %s --who '<your thread title>'" % (TOOL, j.id))


def all_jobs():
    try:
        names = sorted(os.listdir(ROOT))
    except FileNotFoundError:
        return []
    return [Job(n) for n in names if re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", n) and os.path.exists(os.path.join(ROOT, n, "job.json"))]


def job_row(j):
    sp = j.spec()
    st = j.state(sp)
    gens = j.gens()
    le = j.lease() or {}
    man = gens[0][2] if gens else {}
    nc = j.newest_confirmed() if st in ("running", "stalled") else None
    return dict(confirmed_seq=nc[0] if nc else None, job=j.id, state=st, machine=sp.get("machine", ""), title=sp.get("title", ""), owner=sp.get("owner", ""),
                progress=man.get("progress", ""), last_checkpoint_utc=man.get("utc", ""),
                checkpoint_age_s=round(now() - man["t"]) if man else None, seq=gens[0][0] if gens else None,
                run_h=round(man.get("run_s", 0) / 3600, 2) if man else 0,
                holder=le.get("holder") if le.get("token") else None, idle_ok=bool(sp.get("idle_ok")),
                heartbeat_age_s=round(now() - le["hb"]) if le.get("token") else None)


def measure_usage():
    """Size of the whole project folder (about 90 s). Stored for every machine to read."""
    top = os.path.dirname(os.path.dirname(ROOT)) + "/"
    r = subprocess.run(["du", "-sk", top], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    try:
        gb = int(r.stdout.split()[0]) / 1048576.0
    except (ValueError, IndexError):
        return None
    u = dict(gb=round(gb, 3), quota_gb=QUOTA_GB, t=now(), utc=utc(), boot=MYBOOT)
    for path in (ROOT + USAGE_FILE, os.path.join(LOCAL, USAGE_FILE)):    # the mount copy may be dropped when full
        try:
            write_json(path, u)
        except OSError:
            pass
    return u


def read_usage():
    us = [u for u in (read_json(ROOT + USAGE_FILE, tries=1), read_json(os.path.join(LOCAL, USAGE_FILE), tries=1)) if u]
    return max(us, key=lambda u: u.get("t", 0)) if us else None


def measure_usage_once():
    """At most one measurement per machine per 20 minutes, however many jobs start together."""
    try:
        os.makedirs(LOCAL, exist_ok=True)
        lock = os.path.join(LOCAL, "_usage.lock")
        if os.path.exists(lock) and now() - os.stat(lock).st_mtime < 1200:
            return
        with open(lock, "w") as f:
            f.write(utc())
        measure_usage()
    except OSError:
        pass


def storage_report(measure=False):
    """Lines about server-side health: storage use, and checkpoints of other machines that did not arrive."""
    out, probs = [], []
    u = measure_usage() if measure else read_usage()
    if u:
        pct = 100.0 * u["gb"] / QUOTA_GB
        out.append("project storage: %.2f GB of %.0f GB (%.0f%%), measured %d min ago%s"
                   % (u["gb"], QUOTA_GB, pct, (now() - u["t"]) // 60,
                      "" if pct < 85 else "  <-- NEARLY FULL: free space now" if pct < 97 else
                      "  <-- FULL: NEW FILES ARE SILENTLY DROPPED, CHECKPOINTS ARE NOT BEING SAVED"))
    try:
        names = sorted(os.listdir(ROOT))
    except OSError:
        names = []
    for n in names:
        d = os.path.join(ROOT, n)
        if n.startswith("_") or not os.path.isdir(d):
            continue
        if not os.path.exists(d + "/job.json"):
            probs.append("%s: folder exists but job.json never arrived on the server (init was not saved)" % n)
            continue
        if os.path.exists(d + "/DONE.json") or os.path.exists(d + "/STOP"):
            continue
        probs += Job(n).confirm_for_others()[1]
    if probs:
        out.append("NOT SAVED ON THE SERVER (seen from this machine, boot %s):" % MYBOOT)
        out += ["  " + p for p in probs]
        out.append("  These runs exist only on the machines running them. Keep those machines awake, relaunch on the same "
                   "machine, and free project storage. See notes/long-runs.md, 'When storage is full'.")
    return out, probs


def cmd_status(a):
    rows = [job_row(j) for j in all_jobs()]
    report, probs = storage_report(measure=getattr(a, "usage", False))
    if a.stalled:
        rows = [r for r in rows if r["state"] in ("stalled", "new")]
    if a.owner:
        rows = [r for r in rows if a.owner.lower() in (r["owner"] or "").lower()]
    if a.json:
        print(json.dumps(rows, indent=1))
    else:
        if not rows:
            print("no %sjobs" % ("stalled " if a.stalled else ""))
        if report:
            print("\n".join(report) + "\n")
        for r in rows:
            age = "" if r["checkpoint_age_s"] is None else " | checkpoint #%d %d min ago" % (r["seq"], r["checkpoint_age_s"] // 60)
            hold = "" if not r["holder"] or r["state"] != "running" else " | by [%s] hb %d s ago" % (r["holder"], r["heartbeat_age_s"])
            if r["state"] in ("running", "stalled") and r["seq"] is not None:
                age += " (%s)" % ("confirmed by another machine" if r["confirmed_seq"] == r["seq"] else
                                  "last confirmed #%d" % r["confirmed_seq"] if r["confirmed_seq"] is not None else "unconfirmed")
            print("%-8s %s | %.1f h run%s%s" % (r["state"].upper(), r["job"], r["run_h"], age, hold))
            print("         %s%s | owner: %s" % ((r["machine"] + " | ") if r["machine"] else "", r["title"], r["owner"]))
            if r["progress"]:
                print("         progress: %s" % r["progress"])
            if (r["state"] == "running" and r["checkpoint_age_s"] is not None and r["checkpoint_age_s"] > 1800
                    and not r["idle_ok"] and not r["progress"].lower().startswith("waiting")):
                print("         WARNING: running, but no new checkpoint for %d min: a restart now loses that much work "
                      "(the program should checkpoint every 1 to 10 minutes)" % (r["checkpoint_age_s"] // 60))
        st = [r["job"] for r in rows if r["state"] in ("stalled", "new")]
        if st:
            print("\nNot running and not finished: %s" % " ".join(st))
            print("Continue with:  python3 %s run %s --who '<your thread title>'" % (TOOL, " ".join(st)))
    return 1 if (a.stalled and (rows or probs)) else 0


def cmd_show(a):
    j = Job(a.job)
    print(json.dumps(dict(spec=j.spec(), status=job_row(j), lease=j.lease(),
                          done=read_json(j.dir + "DONE.json"), failed=read_json(j.dir + "FAILED.json"),
                          generations=[dict(name=n, utc=m.get("utc"), progress=m.get("progress"),
                                            bytes=sum(f["size"] for f in m["files"].values())) for _, n, m in j.gens()],
                          chunks=[read_json(p, tries=1) for p in sorted(glob.glob(j.dir + "chunks/*.json"))[-8:]]), indent=1))


def cmd_stop(a):
    j = Job(a.job)
    j.spec()
    with open(j.dir + "STOP", "w") as f:
        f.write("%s stop requested by %s: %s\n" % (utc(), a.who or "?", a.why or ""))
    print("STOP written; a running chunk will checkpoint-publish and end within about a minute, and nobody restarts the job. Undo with `retry`.")


def cmd_retry(a):
    j = Job(a.job)
    j.spec()
    for n in ("STOP", "FAILED.json"):
        if os.path.exists(j.dir + n):
            os.remove(j.dir + n)
            print("removed", n)
    for p in sorted(glob.glob(j.dir + "chunks/*.json"))[-3:]:
        r = read_json(p, tries=1)
        if r and r.get("status") == "crashed":
            r["status"] = "crashed-acknowledged"
            write_json(p, r)


def cmd_fetch(a):
    j = Job(a.job)
    seq, man = j.restore(a.dest, lambda m: print(m), use_local=False)
    if seq is None:
        sys.exit("no generations")


def cmd_wait(a):
    """Block (to hold a turn open) while the given jobs have a live runner, at most --max-s seconds.
    Exit 0: all finished. 10: still running, call wait again. 11: nobody is running an unfinished job, relaunch."""
    jobs = list(a.jobs)
    if not jobs:
        for j in all_jobs():
            if j.state() == "running" and (not a.owner or a.owner.lower() in (j.spec().get("owner") or "").lower()):
                jobs.append(j.id)
    if not jobs:
        print("no running jobs to wait for")
        return 11
    t0 = now()
    last_print = 0
    while True:
        st = {jid: Job(jid).state() for jid in jobs}
        running = [jid for jid, v in st.items() if v == "running"]
        pending = [jid for jid, v in st.items() if v in ("stalled", "new")]
        if not running and not (pending and now() - t0 < a.grace_s):
            break
        if now() - t0 >= a.max_s:
            break
        if now() - last_print >= 120:
            last_print = now()
            for jid in jobs:
                r = job_row(Job(jid))
                print("[%s] %s %s%s %s" % (utc(), r["state"].upper(), jid,
                                           "" if r["seq"] is None else " #%d %d s ago" % (r["seq"], r["checkpoint_age_s"]),
                                           r["progress"][:100]), flush=True)
        time.sleep(min(15, max(1, a.max_s - (now() - t0))))
    st = {jid: Job(jid).state() for jid in jobs}
    print("after %d s: %s" % (now() - t0, "; ".join("%s: %s" % kv for kv in st.items())), flush=True)
    if any(v == "running" for v in st.values()):
        print("still running: call `longrun.py wait` again to keep holding the turn")
        return 10
    unfinished = [jid for jid, v in st.items() if v in ("stalled", "new")]
    if unfinished:
        print("not running and not finished, relaunch now: python3 %s run %s --who '<your thread title>'" % (TOOL, " ".join(unfinished)))
        return 11
    return 0


def cmd_run(a):
    jobs = list(a.jobs)
    if a.stalled:
        for j in all_jobs():
            if j.state() in ("stalled", "new") and j.id not in jobs:
                if not a.owner or a.owner.lower() in (j.spec().get("owner") or "").lower():
                    jobs.append(j.id)
    if not jobs:
        print("nothing to run")
        return 0
    if len(jobs) == 1:
        return Runner(Job(jobs[0]), a).run()
    # several jobs: one wrapper process each, in parallel
    base = [sys.executable, TOOL, "run"]
    for k in ("chunk_s", "publish_every_s", "settle_s"):
        if getattr(a, k) is not None:
            base += ["--" + k.replace("_", "-"), str(getattr(a, k))]
    if a.who:
        base += ["--who", a.who]
    procs = [(jid, subprocess.Popen(base + [jid], preexec_fn=lambda: ctypes.CDLL("libc.so.6").prctl(1, signal.SIGTERM))) for jid in jobs]

    def fwd(*_):
        for _, p in procs:
            if p.poll() is None:
                p.terminate()
    signal.signal(signal.SIGTERM, fwd)
    signal.signal(signal.SIGINT, fwd)
    rcs = {jid: p.wait() for jid, p in procs}
    names = {0: "done", 10: "chunk ended, relaunch", 2: "CRASHED", 3: "failed/stopped", 4: "running elsewhere"}
    print("\nsummary: " + "; ".join("%s: %s" % (jid, names.get(rc, "rc %d" % rc)) for jid, rc in rcs.items()), flush=True)
    vals = set(rcs.values())
    return 2 if 2 in vals else 10 if 10 in vals else 0 if vals == {0} else max(vals)


# ---- helper for Python programs: `import longrun` inside the job's source dir -------------
def ckpt_dir():
    d = os.environ.get("LR_CKPT", "ckpt")
    os.makedirs(d, exist_ok=True)
    return d


def atomic_write(name, data):
    """Write bytes/str to $LR_CKPT/name atomically (temp file, fsync, rename)."""
    p = os.path.join(ckpt_dir(), name)
    tmp = p + ".tmp"
    with open(tmp, "wb" if isinstance(data, bytes) else "w") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, p)


def save(state, progress=None, name="state.pkl"):
    """Atomically save a picklable state (and a one-line progress note shown by `status`)."""
    import pickle
    if progress is not None:
        atomic_write("PROGRESS", str(progress) + "\n")
    atomic_write(name, pickle.dumps(state, protocol=4))
    if progress is not None:
        atomic_write("COMMIT", str(time.time()) + "\n")


def load(default=None, name="state.pkl"):
    """The saved state, or default on a fresh start."""
    import pickle
    p = os.path.join(ckpt_dir(), name)
    if not os.path.exists(p):
        return default
    with open(p, "rb") as f:
        return pickle.load(f)


def time_left():
    """Seconds until the wrapper stops this chunk (infinite when run outside the wrapper)."""
    d = os.environ.get("LR_DEADLINE")
    return float(d) - time.time() if d else float("inf")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("init", help="create a job")
    p.add_argument("job")
    p.add_argument("--title", required=True, help="one line: what is computed and why")
    p.add_argument("--machine", help="full TNF name of the machine, if the job is about one")
    p.add_argument("--owner", required=True, help="title of the thread that owns the job")
    p.add_argument("--src", action="append", help="file or directory copied into the job's src/ (repeatable)")
    p.add_argument("--build", help="shell command run in src/ before each chunk, e.g. 'gcc -O2 -o sim sim.c'")
    p.add_argument("--run", required=True, help="shell command run in src/; must resume from $LR_CKPT; exit 0 = job finished")
    p.add_argument("--verify", help="shell command run in src/ after a restore; nonzero exit rejects the checkpoint")
    p.add_argument("--seed-ckpt", help="directory whose files become generation 0 (to adopt an existing run)")
    p.add_argument("--chunk-s", type=int)
    p.add_argument("--publish-every-s", type=int)
    p.add_argument("--keep", type=int)
    p.add_argument("--lease-ttl-s", type=int)
    p.add_argument("--idle-ok", action="store_true", help="the job legitimately waits for long periods without a new checkpoint (no status warning)")
    p.add_argument("--force", action="store_true")
    p.set_defaults(f=cmd_init)
    p = sub.add_parser("run", help="run one chunk of one or more jobs (in parallel)")
    p.add_argument("jobs", nargs="*")
    p.add_argument("--stalled", action="store_true", help="also run every job that is not running and not finished")
    p.add_argument("--owner", help="with --stalled: only jobs whose owner contains this text")
    p.add_argument("--who", help="your thread title (recorded in the lease)")
    p.add_argument("--chunk-s", type=int)
    p.add_argument("--publish-every-s", type=int)
    p.add_argument("--settle-s", type=float)
    p.add_argument("--steal", action="store_true", help="take the lease even if its heartbeat is fresh")
    p.add_argument("--from-scratch", action="store_true", help="ignore existing checkpoints")
    p.set_defaults(f=cmd_run)
    p = sub.add_parser("wait", help="block while jobs are running (holds a turn open); exit 10 = still running, 11 = relaunch")
    p.add_argument("jobs", nargs="*")
    p.add_argument("--owner")
    p.add_argument("--max-s", type=int, default=540, help="return after this long even if still running (default 540, under the 10-minute command limit)")
    p.add_argument("--grace-s", type=int, default=90, help="at the start, give a just-launched job this long to claim its lease")
    p.set_defaults(f=cmd_wait)
    p = sub.add_parser("status", help="list jobs")
    p.add_argument("--stalled", action="store_true", help="only jobs that are neither running nor finished; exit 1 if any")
    p.add_argument("--owner")
    p.add_argument("--json", action="store_true")
    p.add_argument("--usage", action="store_true", help="measure the size of the whole project folder first (about 90 s)")
    p.set_defaults(f=cmd_status)
    for name, f, h in (("show", cmd_show, "full detail of a job"), ("stop", cmd_stop, "ask a job to stop and stay stopped"),
                       ("retry", cmd_retry, "clear STOP / FAILED so the job can run again")):
        p = sub.add_parser(name, help=h)
        p.add_argument("job")
        p.add_argument("--who")
        p.add_argument("--why")
        p.set_defaults(f=f)
    p = sub.add_parser("fetch", help="copy the newest verified checkpoint to a local directory")
    p.add_argument("job")
    p.add_argument("dest")
    p.set_defaults(f=cmd_fetch)
    a = ap.parse_args()
    sys.exit(a.f(a) or 0)


if __name__ == "__main__":
    main()
