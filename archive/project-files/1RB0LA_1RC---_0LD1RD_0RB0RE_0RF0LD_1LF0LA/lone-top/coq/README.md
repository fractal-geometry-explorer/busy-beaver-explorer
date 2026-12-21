TCTheory.v = busycoq BB6 (69c20cb) verify/PR_TranslatedCounter.v lines 1-4424 (theory + Section Gen + Ltacs, no machine modules).
TC_Ours.v  = the 31 local rules of Section Gen proved for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA (SA = A) + exhaust_ours.
Build (in a busycoq BB6 verify/ with Individual62, ES_v3 built):
  coqc -Q . BusyCoq -Q ./BigInt BigInt TCTheory.v   (7.7 min)
  coqc -Q . BusyCoq -Q ./BigInt BigInt TC_Ours.v    (3 s)
Coq 8.20.1. exhaust differs from #428 twice: it needs 8 blank cells (not 7) and leaves 1^9 0 1^7.
