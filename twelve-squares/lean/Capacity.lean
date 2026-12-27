import Geometric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred

/-! The disk of squared radius five has capacity exactly twelve. -/
namespace Twelve
open Finset

private lemma restrict_packing {m n : ℕ} {Q : Fin n → Square}
    (p : Packing Q 5) (f : Fin m → Fin n) (hf : Function.Injective f) :
    Packing (fun i => Q (f i)) 5 :=
  ⟨fun i => p.1 (f i), fun i j hij => p.2 (f i) (f j) (hf.ne hij)⟩

/-- Deleting any square would leave exactly four inner squares. Comparing
two deletions makes every flag equal, which is incompatible with that count. -/
private theorem no_thirteen (B : Bounds) {Q : Fin 13 → Square} (p : Packing Q 5) : False := by
  have drop_one (i : Fin 13) :
      ∑ j, flag (Q j) = flag (Q i) + 4 := by
    let R : Fin 12 → Square := fun j => Q (i.succAbove j)
    have hR : Packing R 5 := restrict_packing p i.succAbove Fin.succAbove_right_injective
    have h4 : nInner R = 4 := (classified B hR).1
    calc
      _ = flag (Q i) + ∑ j, flag (R j) :=
        Fin.sum_univ_succAbove (n := 12) (fun j => flag (Q j)) i
      _ = _ := by simp [sum_flag R, h4]
  have same (i : Fin 13) : flag (Q i) = flag (Q 0) :=
    add_right_cancel ((drop_one i).symm.trans (drop_one 0))
  have total : ∑ j, flag (Q j) = 13 * flag (Q 0) := by
    calc
      _ = ∑ _j : Fin 13, flag (Q 0) := Finset.sum_congr rfl (fun i _ => same i)
      _ = _ := by simp
  have e := total.symm.trans (drop_one 0)
  unfold flag at e
  split at e <;> norm_num at e

/-- Exactly twelve unit squares can be packed in the closed disk of radius √5. -/
theorem capacity (B : Bounds) :
    IsGreatest {n : ℕ | ∃ Q : Fin n → Square, Packing Q 5} 12 := by
  refine ⟨⟨cross,upper⟩, ?_⟩
  rintro n ⟨Q,p⟩
  by_contra h
  have hn : 13 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge h)
  exact no_thirteen B (restrict_packing p (Fin.castLE hn) (Fin.castLE_injective hn))

#print axioms capacity
end Twelve
