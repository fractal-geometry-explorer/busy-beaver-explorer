# Upstream busycoq PR pages: raw reading notes (stopped 2026-11-14 01:55 UTC)

Source: public pages github.com/ccz181078/busycoq/pull/N, read slowly (anonymous fetches rate-limit after ~14 pages/minute).
Merge status below comes from git (PR head is ancestor of BB6).

Merged (25): 1, 5, 14-29, 32, 34-38, 41. Closed unmerged (14): 2, 6-13, 30, 31, 33, 39, 42. Open (29): 3, 4, 40, 43-68.

## Closing reasons read from pages
- 2: ccz181078: "with your hint, this TM was newly proven in verify/UBRRBAHaltv2.v"
- 6-9, 11, 12 (mira-quine equivalence PRs, OpenAI-assisted): closed 2026-10-10 by ccz181078, no comment. 10 same (read later).
- 13: ccz181078 (10-20): "we have a simpler alternative proof in SOMDCv9.v"
- 30, 31 (closed same day, 10-17): author asked if it was because Claude wrote them autonomously. ccz181078: "I closed these 2 PRs because I already have the proofs of these two TMs, and your proofs are much longer. You can prove some other TMs."
- 33 (closed 10-20): ccz181078: "we have an alternative proof in LMv4.v"
- 39 (closed 10-25): author's own note said SOMDCv10.v BinaryHaltCompute may already decide it, "feel free to close"; ccz181078 confirmed "it works".
- 42 (closed 10-29): "your solution is valuable, but I prefer an alternative proof in Sk1Machines_v2.v"
- 40 (open since 10-25): no comments at all. Description says "If you already have these theorems in another form, feel free to close this."

## Pages read with no comments
1, 3, 4, 5 (metadata not shown), 14, 15 (merged silently).

## Batch 2 (01:20 UTC)
- 42: opened 10-27, closed 10-29, comment as above. 10: closed 10-10, no comment.
- 43, 44, 45, 46 (open, alkrssve, 11-03): no comments from anyone. 44 notes coqchk out of memory at 8 GB for one file; 45 is a 1.1 MB certificate file and offers to close if a shorter proof is preferred.

## Batch 3 (01:30 UTC)
- 47-52 (open, Dahoas, 11-03): no comments, no reviews. Each discloses AI-assisted translation from Lean 4.

## Batch 4 (01:40 UTC)
- 53-59 (open; Dahoas, alkrssve, DennisKoshta; 11-03 to 11-06): no comments, no reviews. 58: ~7 GiB peak memory, 1331 s compile, GPT-6 Astra assistance. 55: coqchk partial/not run for some files.
- 60: rate limited on the 8th fetch of the batch (so keep batches to 5, gaps 12 min).

## Batch 5 (01:54 UTC)
- 60 (Yeyito777, 11-07), 61 (thomasreus-bb, 11-09; author closed and reopened it the same day), 62, 63 (DennisKoshta, 11-10; both depend on 61): no comments, no reviews. 60 reports about 280 and 275 core-hours of native_compute.
- 64: rate limited on the 5th fetch. Stopped here: limits were tightening (hit after 14, 8, then 5 pages).

## Not read
64-67 (open), and merged 16-29, 32, 34-38, 41. PR 68 was read earlier by the coordinator: no response.
