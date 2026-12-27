import FiveNum
import FivePoly

/-! The extreme possible center on each radial ray. -/
namespace Hex5
noncomputable section
open Real

structure Arc (x y : ℝ) : Prop where
  hy : 0 ≤ y
  cone : 2*h*y ≤ x
  eq : (x+h)^2 + (y+1/2)^2 = R^2

namespace Arc
variable {x y : ℝ} (a : Arc x y)
include a

lemma nonneg : 0 ≤ x :=
  (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans a.cone

lemma y_max : y ≤ (R-1)/2 := by
  have hf : 2*h*(y+1/2) ≤ x+h := by linarith [a.cone]
  have hs := pow_le_pow_left₀ (by have := h_pos; have := a.hy; positivity) hf 2
  rw [mul_pow,mul_pow,h_sq] at hs
  nlinarith only [hs,a.eq,R_bounds.1]

lemma y_bound : y ≤ 736/1000 := by linarith [a.y_max,R_bounds.2]

lemma lower : 127/100 ≤ x := by
  have hf : (y+1/2)^2 ≤ (R/2)^2 := by
    exact pow_le_pow_left₀ (by linarith [a.hy]) (by linarith [a.y_max]) _
  have hs : (h*R)^2 ≤ (x+h)^2 := by
    rw [mul_pow,h_sq]
    linarith only [hf,a.eq]
  have hh : h*R ≤ x+h := by nlinarith only [hs,a.nonneg,h_pos]
  nlinarith only [hh,h_bounds.1,h_bounds.2,R_bounds.1]

lemma upper : x ≤ D := by
  nlinarith only [D_sq,a.eq,a.hy,D_bounds.1,h_pos,sq_nonneg y]

lemma gap : (D-x)*(D+x+2*h) = y+y^2 := by linarith only [a.eq,D_sq]

lemma gap_bound : gapPoly y ≤ D-x := by
  have hy := a.hy
  have hz := sub_nonneg.mpr a.upper
  have hh : 2*(D+h) ≤ 4842/1000 := by linarith [D_bounds.2,h_bounds.2]
  have ha : y+y^2+(D-x)^2 ≤ 4842/1000*(D-x) := by
    linarith only [a.gap,mul_le_mul_of_nonneg_right hh hz]
  have e₁ : 2065/10000*y ≤ D-x := by
    linarith only [ha,hy,sq_nonneg y,sq_nonneg (D-x)]
  have e₂ : 2065/10000*y+215/1000*y^2 ≤ D-x := by
    have h₁ := pow_le_pow_left₀ (by positivity) e₁ 2
    linarith only [ha,hy,h₁,sq_nonneg y]
  have e₃ : 2065/10000*y+215/1000*y^2+18/1000*y^3 ≤ D-x := by
    have h₂ := pow_le_pow_left₀ (by positivity) e₂ 2
    linarith only [ha,hy,h₂,sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4]
  have h₃ := pow_le_pow_left₀ (by positivity) e₃ 2
  unfold gapPoly
  linarith only [ha,hy,h₃,sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4,
    pow_nonneg hy 5,pow_nonneg hy 6]

lemma x_at_zero (e : y = 0) : x = D := by
  have hs := a.gap
  rw [e] at hs
  have hp : 0 < D+x+2*h := by linarith [a.nonneg,h_pos,D_bounds.1]
  have he : D-x = 0 := (mul_eq_zero.mp (show (D-x)*(D+x+2*h) = 0 by linarith)).resolve_right hp.ne'
  linarith
end Arc

lemma radial_extension {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) :
    ∃ u v : ℝ, Arc u v ∧ ∀ t, 0 < x*cos t+y*sin t →
      x*cos t+y*sin t ≤ u*cos t+v*sin t ∧
      (x*cos t+y*sin t = u*cos t+v*sin t → x = u ∧ y = v) := by
  have hx : 0 ≤ x := (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) hy).trans hc
  rcases hx.eq_or_lt with he|hp
  · have ey : y = 0 := by nlinarith only [hc,hy,he,h_pos]
    refine ⟨D,0,⟨le_rfl,by linarith [D_bounds.1],by simpa using D_sq⟩,?_⟩
    intro t ht
    rw [← he,ey] at ht
    linarith
  let F : ℝ → ℝ := fun z => (z*x+h)^2+(z*y+1/2)^2
  let k := 1+R/x
  have hR : 0 < R := by linarith [R_bounds.1]
  have hk : 1 ≤ k := by unfold k; exact le_add_of_nonneg_right (by positivity)
  have he : k*x = x+R := by unfold k; rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  have hf : Set.Icc (F 1) (F k) (R^2) := by
    constructor
    · simpa [F] using hr
    · unfold F
      rw [he]
      exact le_add_of_le_of_nonneg
        (pow_le_pow_left₀ hR.le (by linarith [h_pos]) 2) (sq_nonneg _)
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hk
    (show ContinuousOn F _ by unfold F; fun_prop) hf
  have hz₀ : 0 ≤ z := by linarith [hz.1]
  refine ⟨z*x,z*y,⟨mul_nonneg hz₀ hy,?_,hz'⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hc hz₀]
  intro t ht
  have hm := mul_le_mul_of_nonneg_right hz.1 ht.le
  refine ⟨by linarith only [hm],fun h' => ?_⟩
  have hs : z = 1 := by
    apply mul_right_cancel₀ ht.ne'
    linarith only [h']
  simp [hs]

lemma center_bound {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) (t : ℝ) :
    x*cos t+y*sin t ≤ D := by
  have hx : 0 ≤ x := (by have := h_pos; positivity : 0 ≤ 2*h*y).trans hc
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg h_pos.le hy)
  have hz : 3*(x^2+y^2) ≤ (2*h*x+y)^2 := by
    have e : 4*h^2*x^2 = 3*x^2 := by rw [h_sq]; ring
    have e' : h*y*(2*h*y) = 3*y^2/2 := by linear_combination 2*y^2 * h_sq
    linarith [sq_nonneg y]
  have hd : x^2+y^2 ≤ D^2 := by
    by_contra! h'
    have hs : (2*h*D)^2 < (2*h*x+y)^2 := by
      rw [mul_pow,mul_pow,h_sq]
      linarith
    have hm' : 2*h*D < 2*h*x+y := by
      have : 0 ≤ 2*h*x+y := by have := h_pos; positivity
      nlinarith
    linarith [D_sq]
  have e : (x*cos t+y*sin t)^2 + (x*sin t-y*cos t)^2 = x^2 + y^2 := by
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq t
  nlinarith only [e,hd,D_bounds.1,sq_nonneg (x*sin t-y*cos t)]

end
end Hex5
