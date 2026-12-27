import FiveSlacks
import FiveEnvelope

/-! Bounds at the knots of the four vertex projections and the envelope. -/
namespace Hex5
noncomputable section
open Real

def pos (x y t : ℝ) : ℝ := (x-h)*cos t+(y-1/2)*sin t
def neg (x y t : ℝ) : ℝ := (x-h)*cos t+(y+1/2)*sin t
def hi (x y t : ℝ) : ℝ := x*cos t+(y-1)*sin t
def lo (x y t : ℝ) : ℝ := x*cos t+(y+1)*sin t

lemma dot_phi_sub (a b r t : ℝ) :
    (a*cos (phi r-t)+b*sin (phi r-t))*den r =
      (a*cos t-b*sin t)*ca r + (a*sin t+b*cos t)*sa r := by
  rw [add_mul,mul_assoc,mul_assoc b,cos_phi_sub,sin_phi_sub]
  ring

lemma dot_phi_add (a b r t : ℝ) :
    (a*cos (phi r+t)+b*sin (phi r+t))*den r =
      (a*cos t+b*sin t)*ca r + (b*cos t-a*sin t)*sa r := by
  rw [add_mul,mul_assoc,mul_assoc b,cos_phi_add,sin_phi_add]
  ring

lemma pos_phi_P (x y r : ℝ) :
    (q-pos x y (phi r+P))*den r =
      q*2*r^2+C*sa r+(D-x)*(cos P*ca r-sin P*sa r)-y*(sin P*ca r+cos P*sa r) := by
  have e₁ : (x-h)*cos P+(y-1/2)*sin P = q-(D-x)*cos P+y*sin P := by
    linarith only [qP]
  have e₂ : (y-1/2)*cos P-(x-h)*sin P = -C+(D-x)*sin P+y*cos P := by
    linarith only [CP]
  rw [pos,sub_mul,dot_phi_add,e₁,e₂,den,ca]
  ring

namespace Arc
variable {x y r : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma at_zero : Good y (x-h) (tail (P-phi r)) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_zero b).trans
  apply le_of_eq
  rw [tail,Real.cos_sub,Real.sin_sub,← cos_phi,← sin_phi]
  ring

lemma at_negL : Good y (x/2-h*y-h) (-tail (phi r)) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_negL b).trans
  apply le_of_eq
  conv_rhs => rw [tail,sub_mul,neg_mul,add_mul,mul_assoc,mul_assoc m,cos_phi,sin_phi]
  unfold ca den q
  ring

lemma at_posL (hs : phi r ≤ E) : Good y (x/2+h*y-h) (mid (L-phi r)) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_posL b hs).trans
  apply le_of_eq
  conv_rhs => rw [mid_L_sub,sub_mul,add_mul,mul_assoc,mul_assoc C,cos_phi,sin_phi]
  unfold ca den q
  ring

lemma at_posL' (hs : E ≤ phi r) : Good y (x/2+h*y-h) (tail (P-(L-phi r))) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_posL' b hs).trans
  apply le_of_eq
  conv_rhs => rw [show P-(L-phi r)=phi r-E by linarith only [EL],tail,sub_mul,dot_phi_sub]
  unfold q
  ring

lemma at_minusL : Good y (neg x y (phi r-L)) (-q) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_minusL b).trans
  apply le_of_eq
  conv_rhs => rw [neg,sub_mul,dot_phi_sub,cos_L,sin_L]
  unfold q C den ca
  ring

lemma at_minusP : Good y (neg x y (phi r-P)) q := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_minusP b).trans
  apply le_of_eq
  have e₁ : (x-h)*cos P-(y+1/2)*sin P = q-(D-x)*cos P-y*sin P := by
    linarith only [qP]
  have e₂ : (x-h)*sin P+(y+1/2)*cos P = C-(D-x)*sin P+y*cos P := by
    linarith only [CP]
  conv_rhs => rw [neg,sub_mul,dot_phi_sub,e₁,e₂,den]
  unfold ca
  ring

lemma at_plusP (hs : phi r ≤ E) : Good y (pos x y (phi r+P)) q := by
  apply good_margin a.hy (den_pos r)
  rw [pos_phi_P]
  exact (b.atPlusP (b.phi_le hs)).trans (a.scaled_plusP b)

lemma at_plusP' (hs : E ≤ phi r) : Good y (hi x y (phi r+P)) q := by
  have he : hi x y (phi r+P) = pos x y (phi r+P)-sin (phi r-E) := by
    rw [hi,pos,show phi r-E = phi r+P-L by linarith only [EL],
      Real.sin_sub,cos_L,sin_L]
    ring
  apply good_margin a.hy (den_pos r)
  rw [he,sub_sub_eq_add_sub,add_sub_right_comm,add_mul,pos_phi_P,sin_phi_sub]
  linarith only [a.scaled_plusP' b hs]

lemma at_plusL : Good y (hi x y (phi r+L)) (-q) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_plusL b).trans
  apply le_of_eq
  conv_rhs => rw [hi,sub_mul,dot_phi_add,cos_L,sin_L]
  unfold q den ca
  ring

end Arc
end
end Hex5
