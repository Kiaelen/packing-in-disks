import HexAcute

/-! The projection estimate, including obtuse normals and equality cases. -/
namespace Hex4
noncomputable section
open Real

lemma Arc.obtuse {A x y t : ℝ} (a : Arc A y)
    (hc : 2*h*y ≤ x) (hp : 2*h-D ≤ x*cos t+y*sin t)
    (hu : π/2 ≤ t) (hv : t ≤ π) :
    x*cos t+(y-1)*sin t + K*|t-shift A y| < 3*q := by
  let z := t - π/2
  have hz : 0 ≤ z := sub_nonneg.mpr hu
  have hz' : z ≤ π/2 := by unfold z; linarith
  have ht : t = π/2 + z := by unfold z; ring
  have cs : cos t = -sin z := by
    rw [ht, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have sn : sin t = cos z := by
    rw [ht, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [cs,sn] at hp
  have hx : 0 ≤ x := (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans hc
  have hz₁ : z ≤ π/6 := by
    by_contra! hn
    have hc' := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hn.le
    have hs' := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      hz' hn.le
    rw [show cos (π/6) = h from Real.cos_pi_div_six] at hc'
    rw [Real.sin_pi_div_six] at hs'
    linarith only [hp,hc, mul_le_mul_of_nonneg_left hc' a.hy,
      mul_le_mul_of_nonneg_left hs' hx, h_bounds.1, D_bounds.2]
  have hy : 41/100 < y := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_pos])
    linarith only [hp,mul_nonneg hx hs,
      mul_le_mul_of_nonneg_left (Real.cos_le_one z) a.hy,h_bounds.1,D_bounds.2]
  have hx₁ : 70/100 < x := by nlinarith only [hc,h_bounds.1,hy]
  have hm : K-h*x ≤ 21/100 := by nlinarith only [K_bounds.2,h_bounds.1,hx₁]
  have he : (K-h*x)*z ≤ 111/1000 := by
    linarith only [mul_le_mul_of_nonneg_right hm hz, hz₁, Real.pi_lt_d2]
  rw [abs_of_nonneg (by linarith [a.shift_range.2,Real.pi_pos] : 0 ≤ t-shift A y),cs,sn]
  have e := mul_le_mul_of_nonneg_left (small_sin_floor hz hz₁) hx
  have e' := mul_le_mul_of_nonneg_left (small_cos_floor hz hz₁)
    (show 0 ≤ 1-y by linarith [a.num_y])
  have e'' := congrArg (fun v => K*v) ht
  dsimp at e''
  linarith only [e,e',e'',he,K_pi,shift_mul A y,q_identity,a.num_lower,q_bounds.2]

def Sharp (x A y t b : ℝ) : Prop :=
  b + K*|t-shift A y| ≤ 3*q ∧
    (b + K*|t-shift A y| = 3*q → x = A ∧ Special A y t)

lemma sharp_of_lt {x A y t b : ℝ} (hb : b+K*|t-shift A y| < 3*q) :
    Sharp x A y t b := ⟨hb.le,fun he => (hb.ne he).elim⟩

lemma sharp_of_dot {x A y t b c : ℝ} (hx : x ≤ A) (hc : 0 < cos t)
    (hb : b ≤ x*cos t+c)
    (h : A*cos t+c + K*|t-shift A y| ≤ 3*q ∧
      (A*cos t+c + K*|t-shift A y| = 3*q → Special A y t)) :
    Sharp x A y t b := by
  have hm := mul_le_mul_of_nonneg_right hx hc.le
  refine ⟨by linarith [h.1],fun he => ⟨?_,h.2 (by linarith [h.1])⟩⟩
  by_contra! hh
  linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne hx hh) hc,h.1]

lemma Arc.sharp_pos {A x y t b : ℝ} (a : Arc A y) (hx : x ≤ A)
    (hu : 0 ≤ t) (hv : t ≤ π/2)
    (hb : b ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hb' : b ≤ x*cos t+y*sin t-|sin t|) : Sharp x A y t b := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hs] at hb hb'
  rcases le_or_gt t (π/3) with he|he
  · have hc : 0 < cos t := by linarith [cos_floor hu he]
    refine sharp_of_dot (c := y*sin t-(h*cos t+sin t/2)) hx hc (by linarith) ?_
    rw [show A*cos t+(y*sin t-(h*cos t+sin t/2)) = (A-h)*cos t+(y-1/2)*sin t by ring]
    exact a.pos_inner hu he
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hv
  exact sharp_of_lt (by linarith only [hb',a.pos_outer he hv,mul_le_mul_of_nonneg_right hx hc])

lemma Arc.sharp_neg {A x y u b : ℝ} (a : Arc A y) (hx : x ≤ A)
    (hu : 0 < u) (hv : u ≤ π/2)
    (hb : b ≤ x*cos (-u)+y*sin (-u)-(h*cos (-u)+|sin (-u)|/2))
    (hb' : b ≤ x*cos (-u)+y*sin (-u)-|sin (-u)|) : Sharp x A y (-u) b := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hu.le (by linarith [Real.pi_pos])
  rw [Real.cos_neg,Real.sin_neg, abs_neg,abs_of_nonneg hs] at hb hb'
  have heq : |-u-shift A y| = u+shift A y := by
    rw [abs_of_nonpos (by linarith [a.shift_range.1] : -u-shift A y ≤ 0)]
    ring
  rcases le_or_gt u (π/3) with he|he
  · have hc : 0 < cos (-u) := by rw [cos_neg]; linarith [cos_floor hu.le he]
    refine sharp_of_dot (c := -y*sin u-(h*cos u+sin u/2)) hx hc
      (by rw [Real.cos_neg]; linarith) ?_
    rw [Real.cos_neg,heq,
      show A*cos u+(-y*sin u-(h*cos u+sin u/2)) = (A-h)*cos u-(y+1/2)*sin u by ring]
    exact a.neg_inner hu he
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hv
  apply sharp_of_lt
  rw [heq]
  linarith only [hb',a.neg_outer he hv,mul_le_mul_of_nonneg_right hx hc]

theorem angle_bound {A x y t b : ℝ} (a : Arc A y) (hx : x ≤ A)
    (hc : 2*h*y ≤ x) (hp : h-D ≤ b) (hu : -π ≤ t) (hv : t ≤ π)
    (hb₀ : b ≤ x*cos t+y*sin t-h)
    (hb : b ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hb' : b ≤ x*cos t+y*sin t-|sin t|) : Sharp x A y t b := by
  have hl : 2*h-D ≤ x*cos t+y*sin t := by linarith
  rcases le_or_gt 0 t with ht|ht
  · rcases le_total t (π/2) with hh|hh
    · exact a.sharp_pos hx ht hh hb hb'
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht hv
    rw [abs_of_nonneg hs] at hb'
    exact sharp_of_lt (by linarith only [hb',a.obtuse hc hl hh hv])
  let u := -t
  have hz : 0 < u := neg_pos.mpr ht
  have hz' : u ≤ π := by dsimp [u]; linarith
  have he : t = -u := (neg_neg t).symm
  rw [he] at hb hb' hl ⊢
  have hs : u ≤ π/2 := by
    by_contra! hn
    rw [Real.cos_neg,Real.sin_neg] at hl
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hz' hn.le
    rw [Real.cos_pi_div_two] at hh
    have ha := (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans hc
    linarith only [hl,mul_nonpos_of_nonneg_of_nonpos ha hh,
      mul_nonneg a.hy (Real.sin_nonneg_of_nonneg_of_le_pi hz.le hz'),h_bounds.1,D_bounds.2]
  exact a.sharp_neg hx hz hs hb hb'

end
end Hex4
