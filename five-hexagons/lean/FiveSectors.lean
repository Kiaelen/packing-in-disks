import FiveOuterNodes

/-! Interpolate on angular sectors cut out by vertex switches and the knots
    of the comparison function. -/
namespace Hex5
noncomputable section
open Real

lemma pos_L (x y : ℝ) : pos x y L = x/2+h*y-h := by
  rw [pos,cos_L,sin_L]
  ring

lemma hi_L (x y : ℝ) : hi x y L = x/2+h*y-h := by
  rw [hi,cos_L,sin_L]
  ring

lemma neg_negL (x y : ℝ) : neg x y (-L) = x/2-h*y-h := by
  rw [neg,cos_neg,sin_neg,cos_L,sin_L]
  ring

lemma lo_negL (x y : ℝ) : lo x y (-L) = x/2-h*y-h := by
  rw [lo,cos_neg,sin_neg,cos_L,sin_L]
  ring

lemma pos_zero (x y : ℝ) : pos x y 0 = x-h := by simp [pos]
lemma neg_zero (x y : ℝ) : neg x y 0 = x-h := by simp [neg]

lemma harmonic_neg (x y : ℝ) : Harmonic (neg x y) := harmonic_line (x-h) (y+1/2)
lemma harmonic_pos (x y : ℝ) : Harmonic (pos x y) := harmonic_line (x-h) (y-1/2)
lemma harmonic_lo (x y : ℝ) : Harmonic (lo x y) := harmonic_line x (y+1)
lemma harmonic_hi (x y : ℝ) : Harmonic (hi x y) := harmonic_line x (y-1)

namespace Arc
variable {x y r t : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma sector_lo (hu : -(π/2) ≤ t) (hv : t ≤ -L) :
    Good y (lo x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ phi r-t by linarith [L_pos]),
    B_large (by linarith)]
  refine interpolate (harmonic_lo x y) (harmonic_last_neg (phi r))
    (a.at_left b) ?_ hu hv (by linarith [Real.pi_pos,L_pos])
  rw [lo_negL,show phi r- -L-L = phi r by ring]
  exact a.at_negL b

lemma sector_neg (hu : -L ≤ t) (hv : t ≤ 0) :
    Good y (neg x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ phi r-t by linarith)]
  rcases le_or_gt t (phi r-L) with hl|hl
  · rw [B_large (by linarith : L ≤ phi r-t)]
    refine interpolate (harmonic_neg x y) (harmonic_last_neg (phi r))
      ?_ ?_ hu hl (by linarith [phi_lt_pi r])
    · rw [neg_negL,show phi r- -L-L = phi r by ring]
      exact a.at_negL b
    · rw [show phi r-(phi r-L)-L = 0 by ring,tail_zero]
      exact a.at_minusL b
  rcases le_or_gt t (phi r-P) with hn|hn
  · rw [B_middle (by linarith : P ≤ phi r-t) (by linarith)]
    refine interpolate (harmonic_neg x y) (harmonic_mid_neg (phi r))
      ?_ ?_ hl.le hn (by unfold P L; linarith [Real.pi_pos])
    · rw [show phi r-(phi r-L) = L by ring,mid_L]
      exact a.at_minusL b
    · rw [show phi r-(phi r-P) = P by ring,mid_P]
      exact a.at_minusP b
  rw [B_small (by linarith : phi r-t ≤ P)]
  refine interpolate (harmonic_neg x y) (harmonic_first_neg (phi r))
    ?_ ?_ hn.le hv (by unfold P; linarith [Real.pi_pos])
  · rw [show P-(phi r-(phi r-P)) = 0 by ring,tail_zero]
    exact a.at_minusP b
  · rw [neg_zero,sub_zero]
    exact a.at_zero b

lemma sector_pos (hu : 0 ≤ t) (hv : t ≤ L) :
    Good y (pos x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  rcases le_or_gt t (phi r) with hl|hl
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),
      B_small (by unfold P; linarith [phi_small b,Real.pi_pos] : phi r-t ≤ P)]
    refine interpolate (harmonic_pos x y) (harmonic_first_neg (phi r))
      ?_ ?_ hu hl (by linarith [phi_lt_pi r])
    · rw [pos_zero,sub_zero]
      exact a.at_zero b
    · rw [sub_self,sub_zero]
      exact a.at_phi b
  rw [abs_of_nonneg (sub_nonneg.mpr hl.le)]
  rcases le_total (phi r) E with hs|hs
  · rcases le_or_gt t (phi r+P) with hn|hn
    · rw [B_small (by linarith : t-phi r ≤ P)]
      refine interpolate (harmonic_pos x y) (harmonic_first_pos (phi r))
        ?_ ?_ hl.le hn (by unfold P; linarith [Real.pi_pos])
      · rw [sub_self,sub_zero]
        exact a.at_phi b
      · rw [show P-(phi r+P-phi r) = 0 by ring,tail_zero]
        exact a.at_plusP b hs
    rw [B_middle (by linarith : P ≤ t-phi r) (by linarith)]
    refine interpolate (harmonic_pos x y) (harmonic_mid_pos (phi r))
      ?_ ?_ hn.le hv (by unfold P L; linarith [Real.pi_pos])
    · rw [show phi r+P-phi r = P by ring,mid_P]
      exact a.at_plusP b hs
    · rw [pos_L]
      exact a.at_posL b hs
  rw [B_small (by linarith [EL] : t-phi r ≤ P)]
  refine interpolate (harmonic_pos x y) (harmonic_first_pos (phi r))
    ?_ ?_ hl.le hv (by unfold L; linarith [Real.pi_pos])
  · rw [sub_self,sub_zero]
    exact a.at_phi b
  · rw [pos_L]
    exact a.at_posL' b hs

lemma sector_hi (hu : L ≤ t) (hv : t ≤ 2*L) :
    Good y (hi x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  have hf : phi r ≤ L := by unfold L; linarith [phi_small b,Real.pi_pos]
  rw [abs_of_nonneg (show 0 ≤ t-phi r by linarith)]
  rcases le_or_gt (phi r+L) t with hl|hl
  · rw [B_large (by linarith : L ≤ t-phi r)]
    refine interpolate (harmonic_hi x y) (harmonic_last_pos (phi r))
      ?_ (a.at_right b) hl hv (by unfold L; linarith [Real.pi_pos])
    rw [show phi r+L-phi r-L = 0 by ring,tail_zero]
    exact a.at_plusL b
  rcases le_total (phi r) E with hs|hs
  · rw [B_middle (by linarith [EL] : P ≤ t-phi r) (by linarith)]
    refine interpolate (harmonic_hi x y) (harmonic_mid_pos (phi r))
      ?_ ?_ hu hl.le (by linarith [phi_lt_pi r])
    · rw [hi_L]
      exact a.at_posL b hs
    · rw [show phi r+L-phi r = L by ring,mid_L]
      exact a.at_plusL b
  rcases le_or_gt t (phi r+P) with hn|hn
  · rw [B_small (by linarith : t-phi r ≤ P)]
    refine interpolate (harmonic_hi x y) (harmonic_first_pos (phi r))
      ?_ ?_ hu hn (by unfold P; linarith [Real.pi_pos])
    · rw [hi_L]
      exact a.at_posL' b hs
    · rw [show P-(phi r+P-phi r) = 0 by ring,tail_zero]
      exact a.at_plusP' b hs
  rw [B_middle (by linarith : P ≤ t-phi r) (by linarith)]
  refine interpolate (harmonic_hi x y) (harmonic_mid_pos (phi r))
    ?_ ?_ hn.le hl.le (by unfold P L; linarith [Real.pi_pos])
  · rw [show phi r+P-phi r = P by ring,mid_P]
    exact a.at_plusP' b hs
  · rw [show phi r+L-phi r = L by ring,mid_L]
    exact a.at_plusL b

end Arc
end
end Hex5
