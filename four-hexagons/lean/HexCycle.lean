import HexConst

/-! Four directions with pairwise nonpositive dot products are quarter turns
    of one another, in some cyclic order. -/
namespace Hex4
open Real

def Apart (f : Fin 4 → ℝ) : Prop := ∀ i j, i ≠ j → cos (f i - f j) ≤ 0

def Cycle (f : Fin 4 → ℝ) (i : Fin 4) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧
    cos (f i-f (σ 1)) = 0 ∧ sin (f i-f (σ 1)) = 1 ∧
    cos (f i-f (σ 2)) = -1 ∧ sin (f i-f (σ 2)) = 0 ∧
    cos (f i-f (σ 3)) = 0 ∧ sin (f i-f (σ 3)) = -1

lemma dot_angles (x y z : ℝ) :
    cos (y-z) = cos (x-y)*cos (x-z)+sin (x-y)*sin (x-z) := by
  rw [← Real.cos_sub, show x-y-(x-z) = -(y-z) by ring, Real.cos_neg]

namespace Apart
variable {f : Fin 4 → ℝ} (h : Apart f)
include h

lemma prod_sine (i j k : Fin 4) (hj : i ≠ j) (hk : i ≠ k) (hjk : j ≠ k) :
    sin (f i-f j)*sin (f i-f k) ≤ 0 := by
  have ha := h j k hjk
  rw [dot_angles (f i)] at ha
  linarith only [ha,mul_nonneg_of_nonpos_of_nonpos (h i j hj) (h i k hk)]

lemma cycle_of_zero (σ : Equiv.Perm (Fin 4)) {i : Fin 4} (h0 : σ 0 = i)
    (hz : sin (f i-f (σ 2)) = 0) : Cycle f i := by
  subst i
  have c2 : cos (f (σ 0)-f (σ 2)) = -1 := by
    have he := Real.sin_sq_add_cos_sq (f (σ 0)-f (σ 2))
    rw [hz] at he
    nlinarith only [he,h _ _ (σ.injective.ne (show (0 : Fin 4) ≠ 2 by decide))]
  have cn : ∀ k : Fin 4, k ≠ 0 → k ≠ 2 →
      cos (f (σ 0)-f (σ k)) = 0 := by
    intro k hk hk'
    have ha := h _ _ (σ.injective.ne hk')
    rw [dot_angles (f (σ 0)),c2,hz] at ha
    linarith only [ha,h _ _ (σ.injective.ne hk.symm)]
  have c1 := cn 1 (by decide) (by decide)
  have c3 := cn 3 (by decide) (by decide)
  have s1 := Real.sin_sq_add_cos_sq (f (σ 0)-f (σ 1))
  have s3 := Real.sin_sq_add_cos_sq (f (σ 0)-f (σ 3))
  rw [c1] at s1
  rw [c3] at s3
  have ps := h.prod_sine (σ 0) (σ 1) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases le_total 0 (sin (f (σ 0)-f (σ 1))) with hp|hp
  · have ss : sin (f (σ 0)-f (σ 1)) = 1 := by nlinarith only [s1,hp]
    rw [ss] at ps
    exact ⟨σ,rfl,c1,ss,c2,hz,c3,by nlinarith only [s3,ps]⟩
  have ss : sin (f (σ 0)-f (σ 1)) = -1 := by nlinarith only [s1,hp]
  rw [ss] at ps
  have st : sin (f (σ 0)-f (σ 3)) = 1 := by nlinarith only [s3,ps]
  refine ⟨(Equiv.swap 1 3).trans σ,?_⟩
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    show Equiv.swap (1:Fin 4) 3 0 = 0 by decide, show Equiv.swap (1:Fin 4) 3 2 = 2 by decide]
  exact ⟨trivial,c3,st,c2,hz,c1,ss⟩

theorem cycle (i : Fin 4) : Cycle f i := by
  let σ := Equiv.swap i (0:Fin 4)
  have h0 : σ 0 = i := Equiv.swap_apply_right _ _
  let y := fun j : Fin 4 => sin (f i-f (σ j))
  have hp : ∀ j k : Fin 4, j ≠ 0 → k ≠ 0 → j ≠ k → y j*y k ≤ 0 := by
    intro j k hj hk hjk
    apply h.prod_sine _ _ _ _ _ (σ.injective.ne hjk)
    · rw [← h0]; exact σ.injective.ne hj.symm
    · rw [← h0]; exact σ.injective.ne hk.symm
  have hn := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg_of_nonpos_of_nonpos
      (hp 1 2 (by decide) (by decide) (by decide))
      (hp 2 3 (by decide) (by decide) (by decide)))
      (hp 3 1 (by decide) (by decide) (by decide))
  have hz : y 1*y 2*y 3 = 0 := by nlinarith only [hn]
  rcases mul_eq_zero.mp hz with hz|hz
  · rcases mul_eq_zero.mp hz with hz|hz
    · refine h.cycle_of_zero ((Equiv.swap 1 2).trans σ) ?_ ?_
      · simpa only [Equiv.trans_apply,show Equiv.swap (1:Fin 4) 2 0 = 0 by decide] using h0
      · simpa only [Equiv.trans_apply,Equiv.swap_apply_right] using hz
    exact h.cycle_of_zero σ h0 hz
  · refine h.cycle_of_zero ((Equiv.swap 2 3).trans σ) ?_ ?_
    · simpa only [Equiv.trans_apply,show Equiv.swap (2:Fin 4) 3 0 = 0 by decide] using h0
    · simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using hz

end Apart
end Hex4
