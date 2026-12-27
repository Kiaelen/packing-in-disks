import HexConst

/-! Bounds on the center of a tile in a canonical sector. -/
namespace Hex4
noncomputable section
open Real

structure Arc (A y : ℝ) : Prop where
  hy : 0 ≤ y
  cone : 2*h*y ≤ A
  eq : (A+h)^2 + (y+1/2)^2 = R^2

lemma reach_arc {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) :
    ∃ A : ℝ, x ≤ A ∧ Arc A y := by
  let d := R^2 - (y+1/2)^2
  have hs : (x+h)^2 ≤ d := by dsimp [d]; linarith
  have hd := (sq_nonneg _).trans hs
  have hx : x+h ≤ √d := by
    nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg d]
  have hxa : x ≤ √d - h := by linarith
  refine ⟨_, hxa, hy, hc.trans hxa, ?_⟩
  rw [sub_add_cancel, Real.sq_sqrt hd]
  unfold d
  ring

lemma center_dot_le {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) (t : ℝ) :
    x*cos t+y*sin t ≤ D := by
  have hx : 0 ≤ x := (by have := h_pos; positivity : 0 ≤ 2*h*y).trans hc
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg h_pos.le hy)
  have hz : 3*(x^2+y^2) ≤ (2*h*x+y)^2 := by
    have e : 4*h^2*x^2 = 3*x^2 := by rw [h_sq]; ring
    have e' : h*y*(2*h*y) = 3*y^2/2 := by linear_combination 2*y^2 * h_sq
    linarith [sq_nonneg y]
  have hd : x^2+y^2 ≤ D^2 := by
    by_contra! h'
    have hs : (2*h*D)^2 < (2*h*x+y)^2 := by
      rw [mul_pow, mul_pow, h_sq]
      linarith
    have hm' : 2*h*D < 2*h*x+y := by
      have : 0 ≤ 2*h*x+y := by have := h_pos; positivity
      nlinarith
    linarith [D_sq]
  have e : (x*cos t+y*sin t)^2 + (x*sin t-y*cos t)^2 = x^2 + y^2 := by
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq t
  nlinarith only [e, hd, D_pos, sq_nonneg (x*sin t-y*cos t)]

namespace Arc
variable {A y : ℝ} (a : Arc A y)
include a

lemma nonneg : 0 ≤ A :=
  (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans a.cone

lemma y_max : y ≤ (R-1)/2 := by
  have hf : 2*h*(y+1/2) ≤ A+h := by linarith [a.cone]
  have hs := pow_le_pow_left₀ (by have := h_pos; have := a.hy; positivity) hf 2
  rw [mul_pow, mul_pow, h_sq] at hs
  nlinarith [a.eq, R_pos]

lemma lower : h*(R-1) ≤ A := by
  have hf : (y+1/2)^2 ≤ (R/2)^2 := by
    exact pow_le_pow_left₀ (by linarith [a.hy]) (by linarith [a.y_max]) _
  have hs : (h*R)^2 ≤ (A+h)^2 := by
    rw [mul_pow, h_sq]
    linarith [a.eq]
  have hh : h*R ≤ A+h := by nlinarith [a.nonneg,h_pos]
  linarith

lemma upper : A ≤ D := by
  nlinarith only [D_sq, a.eq, a.hy, D_pos, h_pos, sq_nonneg y]

lemma num_lower : 107/100 < A := by
  nlinarith [a.lower, h_bounds.1, R_bounds.1]

lemma num_y : y < 62/100 := by linarith [a.y_max, R_bounds.2]

lemma gap : (D-A)*(D+A+2*h) = y+y^2 := by linarith [a.eq, D_sq]

lemma gap_lo : y/5 ≤ D-A := by
  have hd : D+A+2*h ≤ 5 := by linarith [a.upper, D_bounds.2, h_bounds.2]
  linarith [a.gap, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr a.upper), sq_nonneg y]

lemma gap_hi : D-A ≤ y := by
  have hd : 1+y ≤ D+A+2*h := by
    linarith [a.num_lower, D_bounds.1, h_bounds.1, a.num_y]
  have hc : (D-A)*(1+y) ≤ y*(1+y) := by
    linarith [a.gap, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr a.upper)]
  exact (mul_le_mul_iff_left₀ (by linarith [a.hy] : 0 < 1+y)).mp hc

lemma tangent_eq :
    (h*(A+h)+(y+1/2)/2)^2 + ((A+h)/2-h*(y+1/2))^2 = R^2 := by
  linear_combination a.eq + ((A+h)^2+(y+1/2)^2)*h_sq

lemma tangent : 3*A/2+h*y ≤ 2*h*(R-1) := by
  have hp : h*(A+h)+(y+1/2)/2 ≤ R := by
    nlinarith only [a.tangent_eq,R_pos,sq_nonneg ((A+h)/2-h*(y+1/2))]
  have hu : h*A+y/2 ≤ R-1 := by linarith [h_sq]
  have hm := mul_le_mul_of_nonneg_left hu h_pos.le
  have e : h*(h*A) = 3*A/4 := by linear_combination A*h_sq
  linarith

lemma tangent_sharp (he : 3*A/2+h*y = 2*h*(R-1)) :
    A = h*(R-1) ∧ y = (R-1)/2 := by
  have e : h*(h*A) = 3*A/4 := by linear_combination A*h_sq
  have hu : h*A+y/2 = R-1 := by
    apply mul_left_cancel₀ h_pos.ne' (a := h)
    linarith
  have hp : h*(A+h)+(y+1/2)/2 = R := by linarith [h_sq]
  have ht := a.tangent_eq
  rw [hp] at ht
  have hl : (A+h)/2-h*(y+1/2) = 0 := by nlinarith
  have hl' := congrArg (fun z => h*z) hl
  dsimp at hl'
  have e' : h*(h*y) = 3*y/4 := by linear_combination y*h_sq
  have ey : y = (R-1)/2 := by linarith [h_sq]
  rw [ey] at hl
  exact ⟨by linarith,ey⟩

lemma shift_range : 0 ≤ shift A y ∧ shift A y ≤ π/6 := by
  constructor
  · apply (mul_le_mul_iff_right₀ K_pos).mp
    nlinarith only [a.gap_hi, shift_mul A y, h_bounds.1, a.hy]
  · apply (mul_le_mul_iff_right₀ K_pos).mp
    linarith [a.tangent, a.lower, shift_mul A y, contact,
      show K * π = 12 * (h-D/2) from K_pi]

end Arc
end
end Hex4
