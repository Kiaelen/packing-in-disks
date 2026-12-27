import FiveBase

/-! The middle branch of the projection bound is exact for a radial tile. -/
namespace Hex5
noncomputable section
open Real

def T : ℝ := 3*π/10

lemma L_pos : 0 < L := by unfold L; positivity
lemma P_pos : 0 < P := by unfold P; positivity
lemma E_pos : 0 < E := by unfold E; positivity
lemma PL : P < L := by unfold P L; linarith [Real.pi_pos]
lemma TP : P ≤ T := by unfold P T; linarith [Real.pi_pos]
lemma TL : T ≤ L := by unfold T L; linarith [Real.pi_pos]
lemma twice_T : 2*T = P+L := by unfold T P L; ring
lemma EL : E = L-P := by unfold E L P; ring
lemma sin_L : sin L = h := Real.sin_pi_div_three
lemma cos_L : cos L = 1/2 := Real.cos_pi_div_three

lemma A_pos : 0 < A := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/5 by positivity)
    (by linarith [Real.pi_pos])
  unfold A
  positivity

lemma A_cos_T : A*cos T = 1/2 := by
  rw [show T = π/2-π/5 by unfold T; ring,Real.cos_pi_div_two_sub]
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/5 by positivity)
    (by linarith [Real.pi_pos])
  unfold A
  field_simp

lemma A_sin_T : A*sin T = D-h := by
  rw [show T = π/2-π/5 by unfold T; ring,Real.sin_pi_div_two_sub,D]
  ring

lemma A_sin_LT : A*sin (L-T) = q := by
  rw [Real.sin_sub,cos_L,sin_L]
  unfold q
  linarith only [A_sin_T,congrArg (fun z => h*z) A_cos_T]

lemma A_cos_LT : A*cos (L-T) = C := by
  rw [Real.cos_sub,cos_L,sin_L]
  unfold C
  linarith only [A_cos_T,congrArg (fun z => h*z) A_sin_T]

lemma qP : (D-h)*cos P - (1/2)*sin P = q := by
  rw [← A_sin_LT, show L-T = T-P by linarith [twice_T],Real.sin_sub]
  linear_combination cos P * A_sin_T.symm + sin P * A_cos_T

lemma CP : (D-h)*sin P + (1/2)*cos P = C := by
  rw [← A_cos_LT, show L-T = T-P by linarith [twice_T],Real.cos_sub]
  linear_combination sin P * A_sin_T.symm + cos P * A_cos_T.symm

def tail (z : ℝ) : ℝ := q*cos z + m*sin z
def mid (s : ℝ) : ℝ := A*sin (T-s)

lemma tail_zero : tail 0 = q := by simp [tail]

lemma mid_P : mid P = q := by
  rw [mid,show T-P = L-T by linarith [twice_T], A_sin_LT]

lemma mid_L : mid L = -q := by
  rw [mid,show T-L = -(L-T) by ring, Real.sin_neg,mul_neg,A_sin_LT]

lemma mid_L_sub (f : ℝ) : mid (L-f) = -q*cos f + C*sin f := by
  rw [mid,show T-(L-f) = f-(L-T) by ring,Real.sin_sub,← A_sin_LT,← A_cos_LT]
  ring

def B (s : ℝ) : ℝ :=
  if s ≤ P then tail (P-s) else if s ≤ L then mid s else -tail (s-L)

lemma B_small {s : ℝ} (hs : s ≤ P) : B s = tail (P-s) := if_pos hs

lemma B_middle {s : ℝ} (hl : P ≤ s) (hu : s ≤ L) : B s = mid s := by
  rcases hl.eq_or_lt with he|he
  · subst s
    rw [B_small le_rfl,sub_self,tail_zero,mid_P]
  rw [B,if_neg (not_le.mpr he),if_pos hu]

lemma B_large {s : ℝ} (hs : L ≤ s) : B s = -tail (s-L) := by
  rcases hs.eq_or_lt with he|he
  · subst s
    rw [B_middle PL.le le_rfl,sub_self,tail_zero,mid_L]
  rw [B,if_neg (not_le.mpr (PL.trans he)),if_neg (not_le.mpr he)]

lemma B_flip (s : ℝ) : B (P+L-s) = -B s := by
  rcases le_or_gt s P with h|h
  · rw [B_small h,B_large (by linarith : L ≤ P+L-s),show P+L-s-L=P-s by ring]
  rcases le_or_gt s L with h'|h'
  · rw [B_middle h.le h',B_middle (by linarith : P ≤ P+L-s) (by linarith)]
    unfold mid
    rw [show T-(P+L-s) = -(T-s) by linarith [twice_T],Real.sin_neg,mul_neg]
  rw [B_large h'.le,B_small (by linarith : P+L-s ≤ P),neg_neg,
    show P-(P+L-s)=s-L by ring]

end
end Hex5
