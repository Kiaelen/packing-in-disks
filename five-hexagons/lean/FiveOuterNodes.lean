import FiveNodes

/-! Bounds at the three outer endpoints. -/
namespace Hex5
noncomputable section
open Real

lemma tail_mono {s t : ℝ} (hu : 0 ≤ s) (hv : t ≤ L) (hst : s ≤ t) : tail s ≤ tail t := by
  rcases hst.eq_or_lt with h|h
  · rw [h]
  exact (tail_inc hu hv h).le

lemma tail_lt_one {s : ℝ} (hu : 0 ≤ s) (hv : s ≤ L) : tail s < 1 :=
  (tail_mono hu le_rfl hv).trans_lt tail_L_lt

lemma cos_two_L : cos (2*L) = -(1/2) := by
  rw [Real.cos_two_mul,cos_L]
  norm_num

lemma sin_two_L : sin (2*L) = h := by
  rw [Real.sin_two_mul,cos_L,sin_L]
  ring

namespace Arc
variable {x y r : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma at_left : Good y (lo x y (-(π/2))) (-tail (phi r- -(π/2)-L)) := by
  apply good_lt
  rw [lo,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have hs : tail (phi r- -(π/2)-L) < 1 := by
    apply tail_lt_one <;> unfold L <;> linarith [phi_small b,b.phi_nonneg,Real.pi_pos]
  linarith only [hs,a.hy]

lemma at_phi : Good y (pos x y (phi r)) (tail P) := by
  apply good_lt
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [b.phi_nonneg,Real.pi_pos]) (by linarith [Real.pi_pos]) (phi_small b)
  rw [Real.sin_pi_div_six] at hs
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi b.phi_nonneg (phi_lt_pi _).le
  have hm := mul_le_mul_of_nonneg_left (Real.cos_le_one (phi r))
    (show 0 ≤ x-h by linarith [a.lower,h_bounds.2])
  have hh := mul_le_mul_of_nonneg_right a.y_bound hs0
  unfold pos
  linarith only [hm,hh,hs,a.upper,h_bounds.1,D_bounds.2,tail_P_bounds.1]

lemma at_right : Good y (hi x y (2*L)) (-tail (2*L-phi r-L)) := by
  apply good_lt
  rw [hi,cos_two_L,sin_two_L,show 2*L-phi r-L = L-phi r by ring]
  have hn : 0 ≤ L-phi r := by unfold L; linarith [phi_small b,Real.pi_pos]
  rcases le_or_gt y (1/2) with hy|hy
  · have hs := tail_lt_one hn (by linarith [b.phi_nonneg])
    have hh := mul_le_mul_of_nonneg_left hy h_pos.le
    linarith only [hs,hh,h_bounds.1,a.lower]
  have hf : E ≤ phi r := by
    by_contra! h
    linarith only [b.phi_le h.le,hy]
  have ht := tail_mono hn PL.le (by linarith only [hf,EL])
  linarith only [ht,tail_P_bounds.2,a.cone]

end Arc
end
end Hex5
