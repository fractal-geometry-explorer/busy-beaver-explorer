# Lead 16 (PR 93 engine on the 1RB1RE siblings): does not apply (22 Nov 2026)

Machines: 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC and 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF.
They differ from 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF only in F1. In that machine F is PR 93's T3 states E and F merged,
so F1 is T3's E1 (0LF in T3's mirrored frame) - a transition PR 93's macro rules use (it is not the halt that was moved).
Checked by direct simulation from blank tape: F reads 1 first at step 370 (492 times in the first 10^6 steps), and both
siblings leave the base machine's run there (0RE1LC differs from step 371, 0RE1RF from step 376). After that their runs
have nothing in common with the PR 93 engine's: per their READMEs, 0RE1LC is a left-end pump eating runs of ones with an
irregular middle; 0RE1RF is a two-form sweeper with blocks of period-12/15/30 words (own accelerated engine, py/closure).
So "one engine, three machines" is false. The PR 93 engine and lead 15's raw-step classifier are specific to 0RE0RF.
