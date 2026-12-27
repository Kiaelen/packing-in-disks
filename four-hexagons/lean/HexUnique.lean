import HexEquality

/-! Physical uniqueness up to a common rotation and permutation. -/
namespace Hex4
open Real

lemma Model_congr_sub {θ φ δ : ℝ} (hc : cos (φ-θ) = cos δ)
    (hs : sin (φ-θ) = sin δ) (i : Bool) : Model θ i = Model (φ-δ) i := by
  apply Model_congr
  · conv_lhs => rw [show θ = φ-(φ-θ) by ring,Real.cos_sub,hc,hs]
    rw [Real.cos_sub]
  · conv_lhs => rw [show θ = φ-(φ-θ) by ring,Real.sin_sub,hc,hs]
    rw [Real.sin_sub]

theorem four_unique (W : Fin 4 → Tile) (fits : ∀ i, Fits (W i) R)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 4),
      (W (σ 0)).body = Model φ true ∧
      (W (σ 1)).body = Model (φ-π/2) false ∧
      (W (σ 2)).body = Model (φ+π) true ∧
      (W (σ 3)).body = Model (φ+π/2) false := by
  let M := fun i => Classical.choice (mark_exists R_pos.le le_rfl (fits i))
  have fixed := all_fixed disj M
  obtain ⟨i,hi⟩ := horizontal_exists disj M
  obtain ⟨σ,h0,c1,s1,c2,s2,c3,s3⟩ := (marks_apart disj M).cycle i
  have h1 : i ≠ σ 1 := by rw [← h0]; exact σ.injective.ne (by decide)
  have h3 : i ≠ σ 3 := by rw [← h0]; exact σ.injective.ne (by decide)
  have hy1 := ((M i).opposite_types (M (σ 1)) (fixed _) (fixed _)
    (disj _ _ h1) c1).mp hi
  have hy3 := ((M i).opposite_types (M (σ 3)) (fixed _) (fixed _)
    (disj _ _ h3) c3).mp hi
  have c21 : cos ((M (σ 2)).angle-(M (σ 1)).angle) = 0 := by
    rw [dot_angles (M i).angle, c1,s2]
    ring
  have hy2 := ((M (σ 2)).opposite_types (M (σ 1)) (fixed _) (fixed _)
    (disj _ _ (σ.injective.ne (by decide))) c21).mpr hy1
  refine ⟨(M i).angle,σ,?_,?_,?_,?_⟩
  · rw [h0,(M i).fixed_body (fixed _),decide_eq_true hi]
  · rw [(M (σ 1)).fixed_body (fixed _),decide_eq_false hy1]
    exact Model_congr_sub (by rw [c1,Real.cos_pi_div_two]) (by rw [s1,Real.sin_pi_div_two]) _
  · rw [(M (σ 2)).fixed_body (fixed _),decide_eq_true hy2,← sub_neg_eq_add]
    exact Model_congr_sub (by rw [c2,Real.cos_neg,Real.cos_pi])
      (by rw [s2,Real.sin_neg,Real.sin_pi,neg_zero]) _
  · rw [(M (σ 3)).fixed_body (fixed _),decide_eq_false hy3,← sub_neg_eq_add]
    exact Model_congr_sub (by rw [c3,Real.cos_neg,Real.cos_pi_div_two])
      (by rw [s3,Real.sin_neg,Real.sin_pi_div_two]) _

end Hex4
