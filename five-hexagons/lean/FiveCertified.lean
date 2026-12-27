import FiveCert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The rational certificates with the parameter selected for each tile. -/
namespace Hex5
noncomputable section
open Real

structure Certified (y r : ℝ) : Prop where
  hy : 0 ≤ y
  hu : y ≤ 736/1000
  hr : 0 ≤ r
  hv : r ≤ 26752/100000
  low : 1/4 ≤ y → 112/1000 ≤ r
  high : y ≤ 225/1000 → r ≤ 103/1000
  atZero : y/10000 ≤ slackZero y r
  atNegL : y/10000 ≤ slackNegL y r
  atMinusL : y/10000 ≤ slackMinusL y r
  atMinusP : y/10000 ≤ slackMinusP y r
  atPlusP : y ≤ 1/4 → y/10000 ≤ slackPlusP y r
  atPlusP' : 225/1000 ≤ y → y/10000 ≤ slackPlusP' y r
  atPlusL : y/10000 ≤ slackPlusL y r
  atPosL : y ≤ 1/4 → y/10000 ≤ slackPosL y r
  atPosL' : 225/1000 ≤ y → y/10000 ≤ slackPosL' y r

lemma certified {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 736/1000) :
    Certified y (ratio y) := by
  unfold ratio
  rcases le_or_gt y (1/4) with hh|hh
  · rw [if_pos hh]
    exact ⟨hy,hu,by linarith,by linarith,by intro; linarith,by intro; linarith,
      slackZero_00 hy hh,slackNegL_00 hy hh,slackMinusL_00 hy hh,
      slackMinusP_00 hy hh,fun _ => slackPlusP_00 hy hh,
      fun ht => slackPlusP'_00 (by linarith) hh,slackPlusL_00 hy hh,
      fun _ => slackPosL_00 hy hh, fun ht => slackPosL'_00 (by linarith) hh⟩
  rw [if_neg (not_le.mpr hh)]
  have hm : y ≤ 92/125 := by linarith
  refine ⟨hy,hu,by linarith,by linarith,by intro; linarith,by intro; linarith,
    slackZero_10 hh.le hm,slackNegL_10 hh.le hm,slackMinusL_10 hh.le hm,
    slackMinusP_10 hh.le hm,fun hn => (hh.not_ge hn).elim,
    fun _ => slackPlusP'_10 hh.le hm,slackPlusL_10 hh.le hm,
    fun hn => (hh.not_ge hn).elim,fun _ => ?_⟩
  rcases le_total y (1/2) with hn|hn
  · exact slackPosL'_10 hh.le hn
  · exact slackPosL'_11 hn hm

def phi (r : ℝ) : ℝ := 2*arctan r

lemma den_pos (r : ℝ) : 0 < den r := by unfold den; positivity

lemma sa_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sa r := by unfold sa; positivity

namespace Certified
variable {y r : ℝ} (a : Certified y r)
include a

lemma ca_pos : 0 < ca r := by unfold ca; nlinarith only [a.hr,a.hv]

lemma sa_pos : 0 ≤ sa r := sa_nonneg a.hr

lemma phi_nonneg : 0 ≤ phi r := by
  unfold phi
  exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr a.hr)

end Certified
end
end Hex5
