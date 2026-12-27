import FiveNum

/-! Reduction of the geometric radius to its radical form. -/
namespace Hex5
open Real

theorem shift_sq : (D-h)^2 = (5+2*√5)/20 := by
  have hs : 0 < sin (π/5) := fifth_sin_pos
  have hc : cos (π/5)^2 = (3+√5)/8 := by
    rw [cos_pi_div_five]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hi : sin (π/5)^2 = (5-√5)/8 := by linarith [sin_sq_add_cos_sq (π/5)]
  rw [D_shift,div_pow,div_eq_div_iff (by positivity) (by norm_num),mul_pow,hc,hi]
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem mixed_term : 4*h*(D-h) = √(3+6/√5) := by
  have he : (4*h*(D-h))^2 = 3+6/√5 := by
    rw [mul_pow,mul_pow,shift_sq,h_sq]
    have hg : 6/√5 = 6*√5/5 := by
      apply (div_eq_iff (by positivity : √5 ≠ (0:ℝ))).mpr
      linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [hg]; ring
  have hh : 0 < D-h := by linarith [shift_precise.1]
  have hp := h_pos
  rw [←he,sqrt_sq (by positivity)]

theorem R_closed : R = √(7/2+√5/10+√(3+6/√5)) := by
  rw [R,← mixed_term]
  congr 1
  linarith only [shift_sq,h_sq]

end Hex5
