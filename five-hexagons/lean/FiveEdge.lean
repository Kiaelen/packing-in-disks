import FiveArc
import FiveRate
import FiveHarmonic

/-! Elementary numerical estimates needed at the breakpoints. -/
namespace Hex5
noncomputable section
open Real

lemma q_pos : 0 < q := by linarith [q_bounds.1]

lemma tail_const :
    847/1000 ≤ q*cos P+m*sin P ∧ m*cos P-q*sin P ≤ 6434/10000 := by
  have h₁ := mul_le_mul q_bounds.1.le cosP_bounds.1.le (by norm_num) q_pos.le
  have h₂ := mul_le_mul q_bounds.1.le sinP_bounds.1.le (by norm_num) q_pos.le
  unfold m
  constructor <;> linarith only [h₁,h₂,sinP_bounds.1,cosP_bounds.2]

lemma edge_const :
    -(1336/10000) ≤ q*cos E-m*sin E ∧ 10551/10000 ≤ q*sin E+m*cos E := by
  have h₁ := mul_le_mul q_bounds.1.le cosE_bounds.1.le (by norm_num) q_pos.le
  have h₂ := mul_le_mul q_bounds.1.le sinE_bounds.1.le (by norm_num) q_pos.le
  unfold m
  constructor <;> linarith only [h₁,h₂,cosE_bounds.1,sinE_bounds.2]

lemma DH_bound : 1845/1000 ≤ h*D+1/2 := by nlinarith only [h_bounds.1,D_bounds.1]

lemma Arc.gap_nonneg {x y : ℝ} (a : Arc x y) : 0 ≤ gapPoly y := by
  have := a.hy
  unfold gapPoly
  positivity

lemma Certified.phi_le {y r : ℝ} (a : Certified y r) (hφ : phi r ≤ E) :
    y ≤ 1/4 := by
  by_contra! hn
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi a.phi_nonneg
    (show E ≤ π by unfold E; linarith [Real.pi_pos]) hφ
  have hm := mul_lt_mul_of_pos_right (cosE_bounds.1.trans_le hc) (den_pos r)
  rw [cos_phi,ca,den] at hm
  nlinarith only [hm,a.low hn.le]

lemma Certified.phi_ge {y r : ℝ} (a : Certified y r) (hφ : E ≤ phi r) :
    225/1000 ≤ y := by
  by_contra! hn
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi E_pos.le (phi_lt_pi _).le hφ
  have hm := mul_lt_mul_of_pos_right (hc.trans_lt cosE_bounds.2) (den_pos r)
  rw [cos_phi,ca,den] at hm
  nlinarith only [hm,a.hr,a.high hn.le]

lemma Certified.phi_ca {y r : ℝ} (a : Certified y r) :
    0 ≤ ca r/2-h*sa r := by
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := phi r+L)
    (by linarith [a.phi_nonneg,L_pos,Real.pi_pos])
    (by unfold L; linarith [phi_small a])
  have hm := mul_nonneg hc (den_pos r).le
  rw [cos_phi_add,cos_L,sin_L] at hm
  linarith only [hm]

lemma Certified.phi_cp {y r : ℝ} (a : Certified y r) :
    0 ≤ cos P*ca r-sin P*sa r := by
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := phi r+P)
    (by linarith [a.phi_nonneg,P_pos,Real.pi_pos])
    (by unfold P; linarith [phi_small a,Real.pi_pos])
  have hm := mul_nonneg hc (den_pos r).le
  rw [cos_phi_add] at hm
  linarith only [hm]

end
end Hex5
