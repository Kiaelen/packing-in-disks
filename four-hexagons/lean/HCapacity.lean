import HexConst

/-! A trigonometric bound for a family of nonacute directions. -/
namespace Hex4
open Real Finset
variable {n : ℕ}

lemma sum_cos_nn (f : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, cos (f i - f j) := by
  have e : (∑ i, ∑ j, cos (f i - f j)) =
      (∑ i, cos (f i))^2 + (∑ i, sin (f i))^2 := by
    simp_rw [cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul, pow_two]
  rw [e]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The kernel 1 + 2 cos u + cos(2u) is nonpositive on the closed far
semicircle, takes value 4 at zero, and has nonnegative Fourier coefficients. -/
theorem direction_bound (f : Fin n → ℝ) (h : ∀ i j, i ≠ j → cos (f i - f j) ≤ 0) :
    n ≤ 4 := by
  have e (i j : Fin n) :
      1 + 2*cos (f i - f j) + cos (2*f i - 2*f j) ≤ if i = j then 4 else 0 := by
    split
    next he => rw [he,sub_self,sub_self,cos_zero]; norm_num
    next he =>
      rw [← mul_sub,cos_two_mul]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (h i j he)
        (show 0 ≤ 1 + cos (f i-f j) by linarith [neg_one_le_cos (f i-f j)])]
  have b : (∑ i, ∑ j, (1 + 2*cos (f i - f j) + cos (2*f i - 2*f j))) ≤
             ∑ i : Fin n, ∑ j : Fin n, if i = j then (4:ℝ) else 0 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => e i j
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one,sum_ite_eq,mem_univ,if_true] at b
  have h₂ := sum_cos_nn (fun i => 2*f i)
  have hn : (n:ℝ)^2 ≤ (n:ℝ)*4 := by linarith only [b,sum_cos_nn f,h₂]
  have r : (n:ℝ) ≤ 4 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast r

end Hex4

