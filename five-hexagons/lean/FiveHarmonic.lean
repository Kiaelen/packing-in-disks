import FiveTrig

/-! A linear combination of sine and cosine is controlled by its two endpoint
    values on any interval of length less than π. -/
namespace Hex5
noncomputable section
open Real

def Good (y u v : ℝ) : Prop := u ≤ v ∧ (u = v → y = 0)

lemma good_lt {y u v : ℝ} (h : u < v) : Good y u v :=
  ⟨h.le,fun e => (h.ne e).elim⟩

lemma good_margin {y u v d : ℝ} (hy : 0 ≤ y) (hd : 0 < d)
    (h : y/10000 ≤ (v-u)*d) : Good y u v := by
  constructor
  · have hs : 0 ≤ v-u := (mul_nonneg_iff_of_pos_right hd).mp
      (le_trans (by positivity) h)
    exact sub_nonneg.mp hs
  · intro e
    rw [e,sub_self,zero_mul] at h
    linarith

def Harmonic (F : ℝ → ℝ) : Prop :=
  ∀ a b t, F t * sin (b-a) = F a * sin (b-t) + F b * sin (t-a)

lemma harmonic_line (x y : ℝ) : Harmonic (fun t => x*cos t+y*sin t) := by
  intro a b t
  simp only [Real.sin_sub]
  ring

lemma harmonic_first_pos (f : ℝ) : Harmonic (fun t => tail (P-(t-f))) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_first_neg (f : ℝ) : Harmonic (fun t => tail (P-(f-t))) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_mid_pos (f : ℝ) : Harmonic (fun t => mid (t-f)) := by
  intro a b t
  simp only [mid,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_mid_neg (f : ℝ) : Harmonic (fun t => mid (f-t)) := by
  intro a b t
  simp only [mid,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_last_pos (f : ℝ) : Harmonic (fun t => -tail (t-f-L)) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_last_neg (f : ℝ) : Harmonic (fun t => -tail (f-t-L)) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma interpolate {F G : ℝ → ℝ} (hf : Harmonic F) (hg : Harmonic G)
    {a b t y : ℝ} (ha : Good y (F a) (G a)) (hb : Good y (F b) (G b))
    (hu : a ≤ t) (hv : t ≤ b) (hl : b-a < π) : Good y (F t) (G t) := by
  rcases hu.eq_or_lt with he|hu
  · exact he ▸ ha
  rcases hv.eq_or_lt with he|hv
  · exact he.symm ▸ hb
  have h₀ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hl
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hv) (by linarith)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hb.1 h₂.le
  constructor
  · apply (mul_le_mul_iff_left₀ h₀).mp
    rw [hf a b t,hg a b t]
    exact add_le_add (mul_le_mul_of_nonneg_right ha.1 h₁.le) h₃
  · intro ht
    apply ha.2
    have he := hf a b t
    rw [ht, hg a b t] at he
    exact le_antisymm ha.1 ((mul_le_mul_iff_left₀ h₁).mp (by linarith only [he,h₃]))

end
end Hex5
