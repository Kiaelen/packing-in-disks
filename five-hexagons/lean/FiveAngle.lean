import FiveSectors

/-! The projection inequality holds in every direction that can occur in a
    separating pair. Equality requires the actual center to be (D,0). -/
namespace Hex5
noncomputable section
open Real

lemma Good.weaken {y u v w : ℝ} (h : Good y v w) (hc : u ≤ v) : Good y u w :=
  ⟨hc.trans h.1,fun he => h.2 (by linarith only [he,hc,h.1])⟩

lemma Arc.angle_range {x y t : ℝ} (a : Arc x y)
    (hl : -π ≤ t) (hu : t ≤ π) (hp : 0 < x*cos t+y*sin t) :
    -(π/2) ≤ t ∧ t ≤ 2*L := by
  constructor
  · by_contra! hn
    have hv : π/2 ≤ -t := by linarith
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith) hv
    rw [Real.cos_pi_div_two,Real.cos_neg] at hc
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ -t by linarith [Real.pi_pos]) (by linarith)
    rw [Real.sin_neg] at hs
    linarith only [hp,mul_nonpos_of_nonneg_of_nonpos a.nonneg hc,
      mul_nonneg a.hy hs]
  · by_contra! hn
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [L_pos]) hu hn.le
    rw [cos_two_L] at hc
    have hv : π-t ≤ L := by unfold L at *; linarith
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by unfold L; linarith [Real.pi_pos]) hv
    rw [Real.sin_pi_sub,sin_L] at hs
    linarith only [hp,mul_le_mul_of_nonneg_left hc a.nonneg,
      mul_le_mul_of_nonneg_left hs a.hy,a.cone]

lemma Arc.all_angles {x y r t c : ℝ} (a : Arc x y) (b : Certified y r)
    (hl : -π ≤ t) (hu : t ≤ π) (hp : 0 < x*cos t+y*sin t)
    (hc : c ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hc' : c ≤ x*cos t+y*sin t-|sin t|) :
    |t-phi r| ≤ 2*L ∧ Good y c (B |t-phi r|) := by
  obtain ⟨ht,ht'⟩ := a.angle_range hl hu hp
  constructor
  · rw [abs_le]
    unfold L at ht' ⊢
    constructor <;> linarith [b.phi_nonneg,phi_small b]
  rcases le_or_gt t (-L) with hm|hm
  · apply (a.sector_lo b ht hm).weaken
    unfold lo
    linarith only [hc',neg_le_abs (sin t)]
  rcases le_or_gt t 0 with hz|hz
  · apply (a.sector_neg b hm.le hz).weaken
    unfold neg
    linarith only [hc,neg_le_abs (sin t)]
  rcases le_or_gt t L with hm'|hm'
  · apply (a.sector_pos b hz.le hm').weaken
    unfold pos
    linarith only [hc,le_abs_self (sin t)]
  apply (a.sector_hi b hm'.le ht').weaken
  unfold hi
  linarith only [hc',le_abs_self (sin t)]

theorem angle_bound {x y u v t c : ℝ} (a : Arc u v)
    (hs : 0 < x*cos t+y*sin t → x*cos t+y*sin t ≤ u*cos t+v*sin t ∧
      (x*cos t+y*sin t = u*cos t+v*sin t → x = u ∧ y = v))
    (hp : h-D ≤ c) (hl : -π ≤ t) (hu : t ≤ π)
    (hb : c ≤ x*cos t+y*sin t-h)
    (hc : c ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hc' : c ≤ x*cos t+y*sin t-|sin t|) :
    |t-phi (ratio v)| ≤ 2*L ∧ c ≤ B |t-phi (ratio v)| ∧
      (c = B |t-phi (ratio v)| → x = D ∧ y = 0 ∧ v = 0) := by
  have hh : 0 < x*cos t+y*sin t := by linarith only [hp,hb,h_bounds.1,D_bounds.2]
  obtain ⟨he,he'⟩ := hs hh
  let w := u*cos t+v*sin t-(x*cos t+y*sin t)
  obtain ⟨ht,hg⟩ := a.all_angles (c := c+w) (certified a.hy a.y_bound)
    hl hu (hh.trans_le he) (by unfold w; linarith only [hc])
      (by unfold w; linarith only [hc'])
  have hw : c ≤ c+w := le_add_of_nonneg_right (sub_nonneg.mpr he)
  refine ⟨ht,hw.trans hg.1,fun eq => ?_⟩
  have hz := hg.2 (by linarith only [hw,eq,hg.1])
  have heq : w = 0 := by linarith only [hw,eq,hg.1]
  obtain ⟨hx,hy⟩ := he' (sub_eq_zero.mp heq).symm
  exact ⟨hx.trans (a.x_at_zero hz),hy.trans hz,hz⟩

end
end Hex5
