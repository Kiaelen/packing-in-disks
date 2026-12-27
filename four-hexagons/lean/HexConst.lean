import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Constants for four regular hexagons of side one. -/
namespace Hex4
noncomputable section
open Real

def h : ℝ := Real.sqrt 3 / 2
def R : ℝ := (21 - Real.sqrt 145) / 4
def D : ℝ := 2*h*(3-R)
def q : ℝ := h - D/2
def K : ℝ := 12*q/π
def shift (X Y : ℝ) : ℝ := (X/2 + h*Y - D/2)/K

lemma h_sq : h^2 = 3/4 := by
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma h_bounds : 866/1000 < h ∧ h < 867/1000 := by
  have hp : 0 < h := by unfold h; positivity
  constructor <;> nlinarith [h_sq]

lemma h_pos : 0 < h := by linarith [h_bounds.1]

lemma R_bounds : 2239/1000 < R ∧ R < 224/100 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 145 by norm_num)
  unfold R
  constructor <;> nlinarith [Real.sqrt_nonneg 145]

lemma R_pos : 0 < R := by linarith [R_bounds.1]

lemma R_poly : 2*R^2 - 21*R + 37 = 0 := by
  unfold R
  linear_combination Real.sq_sqrt (show (0:ℝ) ≤ 145 by norm_num) / 8

lemma D_bounds : 1316/1000 < D ∧ D < 132/100 := by
  unfold D
  obtain ⟨h₁,h₂⟩ := h_bounds
  obtain ⟨r₁,r₂⟩ := R_bounds
  constructor <;> nlinarith

lemma D_pos : 0 < D := by linarith [D_bounds.1]

lemma D_sq : (D+h)^2 + (1/2:ℝ)^2 = R^2 := by
  unfold D
  linear_combination (7-2*R)^2 * h_sq + R_poly

lemma contact : D/2 + h*(R-1) = 2*h := by unfold D; ring

lemma q_eq : q = h*(R-2) := by unfold q D; ring

lemma q_bounds : 206/1000 < q ∧ q < 2081/10000 := by
  rw [q_eq]
  obtain ⟨h₁,h₂⟩ := h_bounds
  obtain ⟨r₁,r₂⟩ := R_bounds
  constructor <;> nlinarith

lemma K_pi : K * π = 12*q := by rw [K, div_mul_cancel₀ _ Real.pi_pos.ne']

lemma K_bounds : 78/100 < K ∧ K < 81/100 := by
  rw [K, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2, q_bounds.1, q_bounds.2]

lemma K_pos : 0 < K := by linarith [K_bounds.1]

lemma shift_mul (X Y : ℝ) : K * shift X Y = X/2 + h*Y - D/2 := by
  rw [shift, mul_div_cancel₀ _ K_pos.ne']

end
end Hex4
