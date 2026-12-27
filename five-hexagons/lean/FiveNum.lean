import FiveBase

/-! Exact algebra and rational enclosures for the pentagonal construction. -/
namespace Hex5
open Real
noncomputable section

lemma fifth_cos : cos (2*π/5) = (√5-1)/4 := by
  rw [show 2*π/5=2*(π/5) by ring, cos_two_mul, cos_pi_div_five]
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma fifth_second_cos : cos (4*π/5) = -(1+√5)/4 := by
  rw [show 4*π/5=π-π/5 by ring, cos_pi_sub, cos_pi_div_five]
  ring

lemma fifth_sin_pos : 0 < sin (π/5) :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

lemma fifth_cos_pos : 0 < cos (π/5) := by
  rw [cos_pi_div_five]; positivity

lemma h_precise : 866025/1000000 < h ∧ h < 866026/1000000 := by
  constructor <;> nlinarith [h_pos,h_sq]

lemma sqrt5_precise : 22360679/10000000 < √5 ∧ √5 < 22360680/10000000 := by
  constructor <;> nlinarith [sqrt_nonneg (5:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma cos36_precise : 8090169/10000000 < cos (π/5) ∧ cos (π/5) < 8090171/10000000 := by
  rw [cos_pi_div_five]
  constructor <;> linarith [sqrt5_precise.1,sqrt5_precise.2]

lemma sin36_precise : 587785/1000000 < sin (π/5) ∧ sin (π/5) < 587786/1000000 := by
  have hc : cos (π/5)^2 = (3+√5)/8 := by
    rw [cos_pi_div_five]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  constructor <;> nlinarith [fifth_sin_pos, sin_sq_add_cos_sq (π/5),
    sqrt5_precise.1,sqrt5_precise.2]

lemma cos72_precise : 3090169/10000000 < cos (2*π/5) ∧ cos (2*π/5) < 3090171/10000000 := by
  rw [fifth_cos]
  constructor <;> linarith [sqrt5_precise.1,sqrt5_precise.2]

lemma sin72_precise : 951056/1000000 < sin (2*π/5) ∧ sin (2*π/5) < 951057/1000000 := by
  have hc : cos (2*π/5)^2 = (3-√5)/8 := by
    rw [fifth_cos]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hs : 0 < sin (2*π/5) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  constructor <;> nlinarith [sin_sq_add_cos_sq (2*π/5),sqrt5_precise.1,sqrt5_precise.2]

lemma D_shift : D-h=cos (π/5)/(2*sin (π/5)) := by
  unfold D A
  ring

lemma shift_precise : 68818/100000 < D-h ∧ D-h < 68820/100000 := by
  have hs := mul_pos (by norm_num : (0:ℝ) < 2) fifth_sin_pos
  rw [D_shift, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> linarith [cos36_precise.1,cos36_precise.2,sin36_precise.1,sin36_precise.2]

lemma D_bounds : 15542/10000 < D ∧ D < 15543/10000 := by
  constructor <;> linarith [shift_precise.1,shift_precise.2,h_precise.1,h_precise.2]

lemma R_bounds : 2471/1000 < R ∧ R < 2472/1000 := by
  have hr : 0 ≤ R := by unfold R; positivity
  have hlo : 24202/10000 < D+h := by linarith [D_bounds.1,h_precise.1]
  have hhi : D+h < 24204/10000 := by linarith [D_bounds.2,h_precise.2]
  have hsum : 0 < D+h := by linarith
  constructor <;> nlinarith [D_sq,pow_lt_pow_left₀ hlo (by norm_num) (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hhi hsum.le (by decide : 2 ≠ 0)]

lemma q_bounds : 889/10000 < q ∧ q < 89/1000 := by
  unfold q
  constructor <;> linarith [shift_precise.1,shift_precise.2,h_precise.1,h_precise.2]

lemma C_bounds : 8459/10000 < C ∧ C < 8461/10000 := by
  unfold C
  have lo := mul_lt_mul_of_pos_right h_precise.1 (show 0 < D-h by linarith [shift_precise.1])
  have hi := mul_lt_mul_of_pos_right h_precise.2 (show 0 < D-h by linarith [shift_precise.1])
  constructor <;> linarith [shift_precise.1,shift_precise.2]

private lemma side_prod :
    82363/100000 < h*sin (2*π/5) ∧ h*sin (2*π/5) < 82365/100000 := by
  have ps : 0 < sin (2*π/5) := by linarith [sin72_precise.1]
  constructor <;> linarith [mul_lt_mul_of_pos_right h_precise.1 ps,
    mul_lt_mul_of_pos_right h_precise.2 ps,sin72_precise.1,sin72_precise.2]

private lemma edge_prod :
    26761/100000 < h*cos (2*π/5) ∧ h*cos (2*π/5) < 26762/100000 := by
  have pc : 0 < cos (2*π/5) := by linarith [cos72_precise.1]
  constructor <;> linarith [mul_lt_mul_of_pos_right h_precise.1 pc,
    mul_lt_mul_of_pos_right h_precise.2 pc,cos72_precise.1,cos72_precise.2]

lemma cosP_bounds : 6691/10000 < cos P ∧ cos P < 6692/10000 := by
  rw [show P=π-π/3-2*π/5 by unfold P; ring, cos_sub, cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [side_prod.1,side_prod.2,cos72_precise.1,cos72_precise.2]

lemma sinP_bounds : 7431/10000 < sin P ∧ sin P < 7432/10000 := by
  rw [show P=π-π/3-2*π/5 by unfold P; ring, sin_sub, cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [edge_prod.1,edge_prod.2,sin72_precise.1,sin72_precise.2]

lemma cosE_bounds : 9781/10000 < cos E ∧ cos E < 9782/10000 := by
  rw [show E=2*π/5-π/3 by unfold E; ring, cos_sub,cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [side_prod.1,side_prod.2,cos72_precise.1,cos72_precise.2]

lemma sinE_bounds : 2079/10000 < sin E ∧ sin E < 208/1000 := by
  rw [show E=2*π/5-π/3 by unfold E; ring, sin_sub,cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [edge_prod.1,edge_prod.2,sin72_precise.1,sin72_precise.2]

end
end Hex5
