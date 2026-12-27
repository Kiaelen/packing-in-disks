import HexConst
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! One-variable estimates for the separating projections. -/
namespace Hex4
noncomputable section
open Real

lemma slope_point {F G : ℝ → ℝ} (df : ∀ t, HasDerivAt F (G t) t)
    {u v : ℝ} (hu : u < v) : ∃ z : ℝ, u < z ∧ z < v ∧
      F v - F u = G z * (v-u) := by
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope F G hu
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => df t)
  exact ⟨z,hz.1,hz.2,((eq_div_iff (sub_pos.mpr hu).ne').mp e).symm⟩

lemma strict_chord {F G H : ℝ → ℝ} (df : ∀ t, HasDerivAt F (G t) t)
    (dg : ∀ t, HasDerivAt G (H t) t) {u t v : ℝ} (hu : u < t) (hv : t < v)
    (hf : F v < F u) (hc : ∀ z, u ≤ z → z ≤ v → 0 ≤ H z) :
    F t < F u := by
  obtain ⟨x,hx,hx',ex⟩ := slope_point df hu
  obtain ⟨y,hy,hy',ey⟩ := slope_point df hv
  obtain ⟨z,hz,hz',ez⟩ := slope_point dg (hx'.trans hy)
  have hxy : G x ≤ G y := by
    linarith [mul_nonneg (hc z (hx.trans hz).le (hz'.trans hy').le)
      (sub_nonneg.mpr (hx'.trans hy).le)]
  by_contra! hh
  have hG : 0 ≤ G x := by
    by_contra! hn
    linarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hu)]
  linarith [mul_nonneg (hG.trans hxy) (sub_nonneg.mpr hv.le)]

lemma dot_mean (a b : ℝ) {u v : ℝ} (hu : u < v) :
    ∃ z : ℝ, u < z ∧ z < v ∧ a*cos v+b*sin v-(a*cos u+b*sin u) =
      (a*(-sin z)+b*cos z)*(v-u) :=
  slope_point (F := fun t => a*cos t+b*sin t)
    (G := fun t => a*(-sin t)+b*cos t)
    (fun t => ((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)) hu

lemma short_dot {a b u v : ℝ} (ha : a^2 ≤ 1/4) (hb : b^2 ≤ 1/4)
    (hu : u < v) :
    -(K*(v-u)) < a*cos v+b*sin v-(a*cos u+b*sin u) ∧
      a*cos v+b*sin v-(a*cos u+b*sin u) < K*(v-u) := by
  obtain ⟨z,_,_,e⟩ := dot_mean a b hu
  rw [e]
  have he : (a*(-sin z)+b*cos z)^2+(a*cos z+b*sin z)^2 = a^2+b^2 := by
    linear_combination (a^2+b^2)*Real.sin_sq_add_cos_sq z
  have hs : (a*(-sin z)+b*cos z)^2 ≤ 1/2 := by
    linarith [sq_nonneg (a*cos z+b*sin z)]
  have h₁ : -K < a*(-sin z)+b*cos z := by nlinarith only [hs,K_bounds.1]
  have h₂ : a*(-sin z)+b*cos z < K := by nlinarith only [hs,K_bounds.1]
  rw [← neg_mul]
  exact ⟨mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hu),
         mul_lt_mul_of_pos_right h₂ (sub_pos.mpr hu)⟩

lemma steeper {a b v : ℝ} (ha : 107/100 < a) (hb : b ≤ 0)
    (hu : π/3 < v) (hv : v ≤ π/2) :
    a*cos v+b*sin v+K*v < a/2+b*h+K*(π/3) := by
  obtain ⟨z,hz,hz',e⟩ := dot_mean a b hu
  have hs : h ≤ sin z := by
    rw [show h = sin (π/3) from Real.sin_pi_div_three.symm]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hz'.le.trans hv) hz.le
  have hc : 0 ≤ cos z := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) (hz'.le.trans hv)
  have hh : a*(-sin z)+b*cos z < -K := by
    nlinarith only [ha,hs,K_bounds.2,h_bounds.1,mul_nonpos_of_nonpos_of_nonneg hb hc]
  rw [Real.cos_pi_div_three,show sin (π/3) = h from Real.sin_pi_div_three] at e
  linarith [mul_lt_mul_of_pos_right hh (sub_pos.mpr hu)]

lemma cos_floor {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/3) : 1/2 ≤ cos u := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos]) hv

lemma small_cos_floor {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/6) : h ≤ cos u := by
  rw [show h = cos (π/6) from Real.cos_pi_div_six.symm]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos]) hv

lemma small_sin_floor {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ π/6) : h*u ≤ sin u := by
  rcases hu.eq_or_lt with he|hh
  · rw [← he, Real.sin_zero, mul_zero]
  obtain ⟨z,hz,hz',e⟩ := slope_point (F := sin) (G := cos) Real.hasDerivAt_sin hh
  rw [Real.sin_zero, sub_zero, sub_zero] at e
  exact e.symm ▸ mul_le_mul_of_nonneg_right (small_cos_floor hz.le (hz'.le.trans hv)) hu

end
end Hex4
