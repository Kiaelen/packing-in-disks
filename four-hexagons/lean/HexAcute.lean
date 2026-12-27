import HexEnvelope

/-! The projection bound for angles between -π/2 and π/2. -/
namespace Hex4
noncomputable section
open Real

def Special (A y t : ℝ) : Prop :=
  t = π/3 ∨ (t = 0 ∧ A = h*(R-1) ∧ y = (R-1)/2) ∨
    (t = -(π/3) ∧ A = D ∧ y = 0)

lemma q_identity : h-D/2 = q := rfl

namespace Arc
variable {A y : ℝ} (a : Arc A y)
include a

lemma lipschitz_left {u v : ℝ} (hu : u < v) :
    (A-h)*cos v+(y-1/2)*sin v-((A-h)*cos u+(y-1/2)*sin u) < K*(v-u) ∧
    -(K*(v-u)) < (A-h)*cos v+(y-1/2)*sin v-((A-h)*cos u+(y-1/2)*sin u) := by
  have ha : (A-h)^2 ≤ 1/4 := by
    nlinarith only [a.num_lower, a.upper, D_bounds.2, h_bounds.1, h_bounds.2]
  have hb : (y-1/2)^2 ≤ 1/4 := by nlinarith only [a.num_y,a.hy]
  exact (short_dot ha hb hu).symm

omit a in
lemma pos_endpoint (A y : ℝ) :
    (A-h)*cos (π/3)+(y-1/2)*sin (π/3)+K*(π/3-shift A y) = 3*q := by
  rw [Real.cos_pi_div_three, show sin (π/3) = h from Real.sin_pi_div_three]
  linarith only [shift_mul A y,K_pi,q_identity]

lemma pos_inner {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/3) :
    (A-h)*cos u+(y-1/2)*sin u+K*|u-shift A y| ≤ 3*q ∧
      ((A-h)*cos u+(y-1/2)*sin u+K*|u-shift A y| = 3*q → Special A y u) := by
  rcases le_total u (shift A y) with hs|hs
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    rcases hu.eq_or_lt with he|ht
    · subst u
      rw [Real.cos_zero, Real.sin_zero]
      constructor
      · linarith only [a.tangent, contact, shift_mul A y,q_identity]
      intro hh
      exact Or.inr (Or.inl ⟨rfl,a.tangent_sharp
        (by linarith only [hh,shift_mul A y,q_identity,contact])⟩)
    have hb := (a.lipschitz_left ht).1
    rw [Real.cos_zero,Real.sin_zero] at hb
    constructor
    · linarith only [hb,a.tangent,contact,shift_mul A y,q_identity]
    intro hh
    exfalso
    linarith only [hb,hh,a.tangent,contact,shift_mul A y,q_identity]
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  rcases hv.eq_or_lt with he|ht
  · subst u
    exact ⟨(pos_endpoint A y).le,fun _ => Or.inl rfl⟩
  have hb := (a.lipschitz_left ht).2
  constructor
  · linarith only [hb,(pos_endpoint A y)]
  intro hh
  exfalso
  linarith only [hb,hh,(pos_endpoint A y)]

lemma neg_reduction {u : ℝ} (hu : π/4 ≤ u) (hv : u ≤ π/3) :
    (A-h)*cos u-(y+1/2)*sin u+K*(u+shift A y) ≤
      (D-h)*cos u-1/2*sin u+K*u - y/100 := by
  have hp : 0 ≤ u := by linarith [Real.pi_pos]
  have hq := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) hu
  rw [Real.sin_pi_div_four] at hq
  have hm : h-sin u ≤ 19/100 := by linarith [root_two_low,h_bounds.2]
  have e₁ := mul_le_mul_of_nonneg_left hm a.hy
  have e₂ := mul_le_mul_of_nonneg_left (cos_floor hp hv) (sub_nonneg.mpr a.upper)
  linarith only [a.gap_lo,e₁,e₂,shift_mul A y]

lemma neg_inner {u : ℝ} (hu : 0 < u) (hv : u ≤ π/3) :
    (A-h)*cos u-(y+1/2)*sin u+K*(u+shift A y) ≤ 3*q ∧
      ((A-h)*cos u-(y+1/2)*sin u+K*(u+shift A y) = 3*q → Special A y (-u)) := by
  rcases le_total u (π/4) with he|ht
  · have hs := a.negative_short hu he
    exact ⟨hs.le,fun hh => (hs.ne hh).elim⟩
  have hr := a.neg_reduction ht hv
  have he : (D-h)*cos (π/3)-1/2*sin (π/3)+K*(π/3) = 3*q := by
    rw [Real.cos_pi_div_three,show sin (π/3) = h from Real.sin_pi_div_three]
    linarith only [K_pi,q_identity]
  rcases hv.eq_or_lt with hh|hl
  · subst u
    constructor
    · linarith only [hr,he,a.hy]
    intro hh
    have hy : y = 0 := by linarith only [hr,he,a.hy,hh]
    exact Or.inr (Or.inr ⟨rfl,by linarith [a.gap_hi,a.upper],hy⟩)
  have ha : (D-h)^2 ≤ 1/4 := by nlinarith [D_bounds.1, D_bounds.2,h_bounds.1,h_bounds.2]
  have hb := (short_dot ha (show (-(1/2:ℝ))^2 ≤ 1/4 by norm_num) hl).1
  constructor
  · linarith only [hr,he,hb,a.hy]
  intro hh
  exfalso
  linarith only [hh,hr,he,hb,a.hy]

lemma pos_outer {u : ℝ} (hu : π/3 < u) (hv : u ≤ π/2) :
    A*cos u+(y-1)*sin u+K*|u-shift A y| < 3*q := by
  rw [abs_of_nonneg (by linarith [a.shift_range.2,Real.pi_pos] : 0 ≤ u-shift A y)]
  have hs := steeper a.num_lower (show y-1 ≤ 0 by linarith [a.num_y]) hu hv
  linarith only [hs,shift_mul A y,K_pi,q_identity]

lemma neg_outer {u : ℝ} (hu : π/3 < u) (hv : u ≤ π/2) :
    A*cos u+(-y-1)*sin u+K*(u+shift A y) < 3*q := by
  have hs := steeper a.num_lower (show -y-1 ≤ 0 by linarith [a.hy]) hu hv
  linarith only [hs,shift_mul A y,K_pi,q_identity,a.upper]

end Arc
end
end Hex4
