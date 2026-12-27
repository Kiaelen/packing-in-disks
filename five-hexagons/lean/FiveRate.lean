import FiveCertified
import FiveTrig

/-! Half-angle coordinates for the direction assigned to a tile. -/
namespace Hex5
noncomputable section
open Real

lemma phi_lt_pi (r : ℝ) : phi r < π := by
  unfold phi
  linarith [Real.arctan_lt_pi_div_two r]

lemma cos_phi (r : ℝ) : cos (phi r)*den r = ca r := by
  rw [phi,Real.cos_two_mul,Real.cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
  unfold den ca
  have h : 0 < 1+r^2 := by positivity
  field_simp
  ring

lemma sin_phi (r : ℝ) : sin (phi r)*den r = sa r := by
  rw [phi,Real.sin_two_mul,Real.cos_arctan,Real.sin_arctan]
  unfold den sa
  have h : 0 < 1+r^2 := by positivity
  have hs : 0 < √(1+r^2) := by positivity
  field_simp
  rw [Real.sq_sqrt h.le]

lemma cos_phi_add (r t : ℝ) :
    cos (phi r+t)*den r = ca r*cos t-sa r*sin t := by
  rw [Real.cos_add,← cos_phi,← sin_phi]
  ring

lemma cos_phi_sub (r t : ℝ) :
    cos (phi r-t)*den r = ca r*cos t+sa r*sin t := by
  rw [Real.cos_sub,← cos_phi,← sin_phi]
  ring

lemma sin_phi_add (r t : ℝ) :
    sin (phi r+t)*den r = sa r*cos t+ca r*sin t := by
  rw [Real.sin_add,← cos_phi,← sin_phi]
  ring

lemma sin_phi_sub (r t : ℝ) :
    sin (phi r-t)*den r = sa r*cos t-ca r*sin t := by
  rw [Real.sin_sub,← cos_phi,← sin_phi]
  ring

lemma phi_small {y r : ℝ} (a : Certified y r) : phi r ≤ π/6 := by
  by_contra! hh
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (phi_lt_pi _).le hh
  rw [show cos (π/6) = h from Real.cos_pi_div_six] at hc
  have hm := mul_lt_mul_of_pos_right (hc.trans h_bounds.2) (den_pos r)
  rw [cos_phi,ca,den] at hm
  nlinarith only [hm,a.hr,a.hv]

end
end Hex5
