import FiveEdge

/-! The symmetric, strictly decreasing envelope for the angular displacement. -/
namespace Hex5
noncomputable section
open Real

lemma tail_P_bounds : 847/1000 ≤ tail P ∧ tail P < h := by
  constructor
  · exact tail_const.1
  have hc := mul_le_mul_of_nonneg_left cosP_bounds.2.le q_pos.le
  unfold tail m
  linarith only [hc,q_bounds.2,sinP_bounds.2,h_bounds.1]

lemma tail_L_lt : tail L < 1 := by
  rw [tail,cos_L,sin_L]
  unfold m
  linarith only [q_bounds.2,h_bounds.2]

lemma tail_inc {s t : ℝ} (hu : 0 ≤ s) (hv : t ≤ L) (hst : s < t) : tail s < tail t := by
  have hs : 0 < sin ((t-s)/2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by unfold L at hv; linarith [Real.pi_pos])
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ (t+s)/2 by linarith) (show L ≤ π by unfold L; linarith [Real.pi_pos])
    (by linarith)
  rw [cos_L] at hc
  have he : 0 < m*cos ((t+s)/2)-q*sin ((t+s)/2) := by
    unfold m
    linarith only [hc,q_bounds.2,
      mul_le_mul_of_nonneg_left (Real.sin_le_one ((t+s)/2)) q_pos.le]
  have hb := mul_pos hs he
  apply sub_pos.mp
  rw [show tail t-tail s = q*(cos t-cos s)+m*(sin t-sin s) by unfold tail; ring,
    Real.cos_sub_cos, Real.sin_sub_sin]
  linarith only [hb]

lemma mid_dec {s t : ℝ} (hu : P ≤ s) (hv : t ≤ L) (hst : s < t) : mid t < mid s := by
  unfold mid
  apply mul_lt_mul_of_pos_left _ A_pos
  apply sub_pos.mp
  rw [Real.sin_sub_sin]
  unfold P at hu
  unfold L at hv
  unfold T
  have hp := Real.pi_pos
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith)))
    (Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith,by linarith⟩))

private lemma join_dec {F : ℝ → ℝ} {a b c : ℝ}
    (f : ∀ {s t : ℝ}, a ≤ s → t ≤ b → s < t → F t < F s)
    (g : ∀ {s t : ℝ}, b ≤ s → t ≤ c → s < t → F t < F s)
    {s t : ℝ} (hu : a ≤ s) (hv : t ≤ c) (hst : s < t) : F t < F s := by
  rcases le_or_gt t b with h|h
  · exact f hu h hst
  rcases le_or_gt b s with h'|h'
  · exact g h' hv hst
  exact (g le_rfl hv h).trans (f hu le_rfl h')

lemma B_dec {s t : ℝ} (hu : 0 ≤ s) (hv : t ≤ 2*L) (hst : s < t) : B t < B s := by
  refine join_dec (F := B) (b := L)
    (fun {a b} ha hb hab => ?_) (fun {a b} ha hb hab => ?_) hu hv hst
  · refine join_dec (F := B) (b := P)
      (fun {c d} hc hd hcd => ?_) (fun {c d} hc hd hcd => ?_) ha hb hab
    · rw [B_small hd,B_small (hcd.le.trans hd)]
      exact tail_inc (by linarith) (by linarith [PL]) (by linarith)
    · rw [B_middle (hc.trans hcd.le) hd,B_middle hc (hcd.le.trans hd)]
      exact mid_dec hc hd hcd
  · rw [B_large (ha.trans hab.le),B_large ha,neg_lt_neg_iff]
    exact tail_inc (by linarith) (by linarith) (by linarith)

lemma B_pair {d e : ℝ} (hd' : d ≤ 2*L)
    (he' : e ≤ 2*L) (hb : 0 ≤ B d+B e)
    (hlo : h-D ≤ B d) : d+e ≤ P+L := by
  have hcap : d ≤ P+L := by
    by_contra! hh
    have hn := B_dec (by linarith [P_pos,L_pos] : 0 ≤ P+L) hd' hh
    rw [B_large (by linarith [P_pos] : L ≤ P+L), add_sub_cancel_right] at hn
    linarith only [hlo,hn,tail_P_bounds.1,h_bounds.1,D_bounds.2]
  by_contra! hh
  have hn := B_dec (sub_nonneg.mpr hcap) he' (by linarith : P+L-d < e)
  rw [B_flip] at hn
  linarith

end
end Hex5
