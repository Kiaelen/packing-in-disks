import HexBounds
import HexCalculus

/-! An upper envelope for negative angles between zero and π/4.
    It comes from Cauchy–Schwarz on the outermost vertex. -/
namespace Hex4
noncomputable section
open Real

def envelope (u : ℝ) : ℝ := 2*R*cos (π/6+u/2) - 2*h*cos u + K*u
def envelope' (u : ℝ) : ℝ := -(R*sin (π/6+u/2)) + 2*h*sin u + K
def envelope'' (u : ℝ) : ℝ := -(R/2*cos (π/6+u/2)) + 2*h*cos u

lemma envelope_deriv (t : ℝ) : HasDerivAt envelope (envelope' t) t := by
  have a := (((hasDerivAt_id' t).div_const 2).const_add (π/6)).cos.const_mul (2*R)
  have b := (Real.hasDerivAt_cos t).const_mul (2*h)
  have c := (hasDerivAt_id' t).const_mul K
  unfold envelope envelope'
  convert (a.sub b).add c using 1
  ring

lemma envelope_deriv' (t : ℝ) : HasDerivAt envelope' (envelope'' t) t := by
  have a := ((((hasDerivAt_id' t).div_const 2).const_add (π/6)).sin.const_mul R).neg
  have b := (Real.hasDerivAt_sin t).const_mul (2*h)
  unfold envelope' envelope''
  convert (a.add b).add_const K using 1
  ring

lemma envelope_convex (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ π/4) : 0 ≤ envelope'' u := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (y := π/6+u/2) hu
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h₀ : 0 ≤ cos u := by linarith [cos_floor hu (by linarith [Real.pi_pos])]
  have hi : R/2 ≤ 2*h := by linarith [R_bounds.2,h_bounds.1]
  unfold envelope''
  linarith [mul_le_mul_of_nonneg_left hc R_pos.le, mul_le_mul_of_nonneg_right hi h₀]

lemma root_two_low : (1414:ℝ)/1000 < √2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]

lemma half_cos_bound : cos (π/6 + π/4/2) < 61/100 := by
  have hc := Real.cos_two_mul (π/6+π/4/2)
  rw [show 2*(π/6+π/4/2) = π/3 + π/4 by ring, Real.cos_add,
      Real.cos_pi_div_three, Real.cos_pi_div_four, Real.sin_pi_div_four,
      show sin (π/3) = h from Real.sin_pi_div_three] at hc
  have hl : (h-1/2)*√2 > 516/1000 := by
    nlinarith only [h_bounds.1, root_two_low]
  nlinarith only [hc,hl]

lemma envelope_zero : envelope 0 = h + D/2 + 3*q := by
  unfold envelope q
  rw [Real.cos_zero, zero_div, add_zero, show cos (π/6) = h from Real.cos_pi_div_six]
  linarith [contact]

lemma envelope_drop : envelope (π/4) < envelope 0 := by
  rw [envelope_zero]
  unfold envelope
  rw [Real.cos_pi_div_four]
  have hs : R*cos (π/6+π/4/2) < (224/100)*(61/100) := by
    exact lt_trans (mul_lt_mul_of_pos_left half_cos_bound R_pos)
      (mul_lt_mul_of_pos_right R_bounds.2 (by norm_num))
  have he : 1224/1000 < h*√2 := by nlinarith only [h_bounds.1,root_two_low]
  linarith only [hs,he,h_bounds.1,D_bounds.1,K_pi]

lemma envelope_lt {u : ℝ} (hu : 0 < u) (hv : u ≤ π/4) :
    envelope u < h+D/2+3*q := by
  rw [← envelope_zero]
  rcases hv.eq_or_lt with he|ht
  · exact he.symm ▸ envelope_drop
  exact strict_chord envelope_deriv envelope_deriv' hu ht envelope_drop envelope_convex

lemma envelope_circle (u : ℝ) :
    (cos u+1/2)^2 + (h-sin u)^2 = (2*cos (π/6+u/2))^2 := by
  have hc := Real.cos_two_mul (π/6+u/2)
  rw [show 2*(π/6+u/2) = π/3 + u by ring, Real.cos_add,
      Real.cos_pi_div_three, show sin (π/3) = h from Real.sin_pi_div_three] at hc
  linarith only [hc,Real.sin_sq_add_cos_sq u,h_sq]

lemma Arc.envelope_dot {A y : ℝ} (a : Arc A y) {u : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ π/4) :
    (A+h)*(cos u+1/2)+(y+1/2)*(h-sin u) ≤ 2*R*cos (π/6+u/2) := by
  have hp : 0 ≤ 2*R*cos (π/6+u/2) := by
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := π/6+u/2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have := R_pos
    positivity
  have hs : ((A+h)*(cos u+1/2)+(y+1/2)*(h-sin u))^2 +
      ((A+h)*(h-sin u)-(y+1/2)*(cos u+1/2))^2 = (2*R*cos (π/6+u/2))^2 := by
    linear_combination ((cos u+1/2)^2+(h-sin u)^2)*a.eq + R^2*envelope_circle u
  nlinarith only [hs,hp,sq_nonneg ((A+h)*(h-sin u)-(y+1/2)*(cos u+1/2))]

lemma Arc.negative_short {A y : ℝ} (a : Arc A y) {u : ℝ}
    (hu : 0 < u) (hv : u ≤ π/4) :
    (A-h)*cos u-(y+1/2)*sin u + K*(u+shift A y) < 3*q := by
  have he := envelope_lt hu hv
  unfold envelope at he
  linarith only [he, a.envelope_dot hu.le hv, shift_mul A y]

end
end Hex4
