import TM.ReturnWords

/-! # The two starts: the same table from blank tape in state A and in state F -/

namespace TM.ReturnWalk

open TM St

/-- The word after 625 steps from state A. -/
def seedA : Word := wma (putd 3 (.x 0 (.w1 (.d 0 (.x 0 (.w1 (.x 0 (.d 0 (.w1 (.w1 .nil))))))))))
/-- The word after 644 steps from state F: one more 1 at the end. -/
def seedF : Word := wma (putd 3 (.x 0 (.w1 (.d 0 (.x 0 (.w1 (.x 0 (.d 0 (.w1 (.w1 (.w1 .nil)))))))))))

/-- The cells right of the head after 625 steps from state A; from state F there is one more 1. -/
def cellsA : List Bool :=
  [false, true, false, false, true, false, false, true, false, true, true, true, false, true, true, true, false, true, true, true,
   false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, true, true, true]

theorem boot {n q w} (r : List Bool) (h : fsteps tm n (FCfg.blank q) = some ⟨[false, true, false, true], r, A⟩)
    (hr : app r blank = w) : Rch (blankCfg q) (RH A (xs 2 (cons false blank)) w) :=
  ⟨n, by rw [blank_reaches tm h, cons_false_blank, ← hr]; rfl⟩

theorem boot_A : Rch (blankCfg A) (RH A (xs 2 (cons false blank)) (seedA.den blank)) :=
  boot (n := 625) cellsA (by decide +kernel) rfl
theorem boot_F : Rch (blankCfg F) (RH A (xs 2 (cons false blank)) (seedF.den blank)) :=
  boot (n := 644) (cellsA ++ [true]) (by decide +kernel) rfl

/-- The table halts from blank tape in state A if the evaluator finds the halt after `n` returns. -/
theorem halts_A {f n} (h : check f n seedA = true) : Halts tm (blankCfg A) := boot_A.halts (check_ok h)
/-- The same for state F. -/
theorem halts_F {f n} (h : check f n seedF = true) : Halts tm (blankCfg F) := boot_F.halts (check_ok h)

end TM.ReturnWalk
