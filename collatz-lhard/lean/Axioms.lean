import Basic
import Finite
import Twelve
import Ord

/-! What each theorem rests on: `lean Axioms.lean` prints the axioms.  `propext`, `Classical.choice` and `Quot.sound`
are the standard ones.  Nothing here uses `native_decide` or `sorry`. -/

#print axioms Collatz.shift
#print axioms Collatz.affine_form
#print axioms Collatz.pair_step
#print axioms Collatz.switch
#print axioms Collatz.switch_swaps
#print axioms Collatz.prefix_steps
#print axioms Collatz.seed_length
#print axioms Collatz.mod8_table
#print axioms Collatz.pstep_sound
#print axioms Collatz.lemma2_path
#print axioms Collatz.launch_up
#print axioms Collatz.launch_down
#print axioms Collatz.descend
#print axioms Collatz.blockA
#print axioms Collatz.blockB
#print axioms Collatz.Block.comp
#print axioms Collatz.runs_every_word
#print axioms Collatz.tw_transposition
#print axioms Collatz.transpositions
#print axioms Collatz.Ord.ord_walk_small
