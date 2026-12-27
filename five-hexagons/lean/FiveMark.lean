import FiveAngle
import FiveExact
import FiveSeparate

/-! Turn local projection inequalities into pairwise angular constraints. -/
namespace Hex5
open Real
noncomputable section

def Fixed (w : Tile) (r α : ℝ) : Prop :=
  R^2 ≤ r^2 ∧ w.body = {p | shell (X α p-D) (Y α p)}

structure Mark (w : Tile) (r : ℝ) where
  angle : ℝ
  bound : ∀ a, low w a ≤ D-h ∧
    (h-D ≤ low w a → ∃ d : ℝ, cos (a-angle) = cos d ∧ sin (a-angle) = sin d ∧
      |d| ≤ 2*L ∧ low w a ≤ B |d| ∧
      (low w a = B |d| → Fixed w r angle))

lemma fixed_at_zero {w : Tile} {r θ ε x y v : ℝ}
    (he : ε=1 ∨ ε= -1) (hv : (x+h)^2+(y+1/2)^2 ≤ r^2)
    (hb : ∀ p, p ∈ w.body ↔ shell (X θ p-x) (ε*Y θ p-y))
    (hz : x = D ∧ y = 0 ∧ v = 0) : Fixed w r (θ+ε*phi (ratio v)) := by
  obtain ⟨rfl,rfl,rfl⟩ := hz
  have hp : phi (ratio 0) = 0 := by simp [ratio,phi]
  rw [hp,mul_zero,add_zero]
  constructor
  · rw [zero_add,D_sq] at hv
    exact hv
  ext p
  rw [Set.mem_setOf_eq,hb,sub_zero]
  rcases he with rfl|rfl
  · rw [one_mul]
  rw [neg_one_mul,shell,shell,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  exact and_congr_right (fun _ => and_comm)

lemma mark_exists {w : Tile} {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hf : Fits w r) : Nonempty (Mark w r) := by
  obtain ⟨x,y,θ,ε,hε,hy,hc,hv,hb,hn⟩ := canonical_exact hf
  have hv' := hv.trans (pow_le_pow_left₀ hr hR 2)
  obtain ⟨u,v,ar,hg⟩ := radial_extension hy hc hv'
  refine ⟨⟨θ+ε*phi (ratio v),?_⟩⟩
  intro a
  obtain ⟨t,ht,ht',hc',hs',hl,h₁,h₂⟩ := hn a
  refine ⟨by linarith only [hl,center_bound hy hc hv' t],fun hp =>
    ⟨ε*(t-phi (ratio v)),?_,?_,?_⟩⟩
  · rw [← sub_sub,hc']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.cos_neg]
  · rw [← sub_sub,hs']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.sin_neg]
  rw [abs_mul,show |ε| = 1 by rcases hε with rfl|rfl <;> norm_num,one_mul]
  obtain ⟨hg₁,hg₂,hg₃⟩ := angle_bound ar (hg t) hp ht ht' hl h₁ h₂
  exact ⟨hg₁,hg₂,fun he => fixed_at_zero hε hv hb (hg₃ he)⟩

lemma Mark.separation {w v : Tile} {r : ℝ} (s : Mark w r) (t : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body)) :
    cos (s.angle-t.angle) ≤ cos (2*π/5) ∧
      (cos (s.angle-t.angle) = cos (2*π/5) → Fixed w r s.angle) := by
  obtain ⟨a,ha⟩ := separate w v hd
  have hlo : h-D ≤ low w a := by linarith only [ha,(t.bound (a+π)).1]
  obtain ⟨d,cd,sd,hd',bd,ed⟩ := (s.bound a).2 hlo
  obtain ⟨e,ce,se,he',be,_⟩ := (t.bound (a+π)).2
    (by linarith only [ha,(s.bound a).1])
  have hsum := B_pair hd' he' (by linarith only [ha,bd,be]) (hlo.trans bd)
  have hsub : |e-d| ≤ |d|+|e| := by
    rw [abs_sub_comm]
    exact abs_sub d e
  have hmax : P+L ≤ π := by unfold P L; linarith [Real.pi_pos]
  have heq : cos (s.angle-t.angle) = -cos |e-d| := by
    have he : a+π-t.angle-(a-s.angle) = s.angle-t.angle+π := by ring
    rw [Real.cos_abs,Real.cos_sub e d,← ce,← cd,← se,← sd,← Real.cos_sub,he,
      Real.cos_add_pi,neg_neg]
  have heq' : cos (2*π/5) = -cos (P+L) := by
    rw [show 2*π/5=π-(P+L) by unfold P L; ring,Real.cos_pi_sub]
  rw [heq,heq']
  constructor
  · exact neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hmax
      (hsub.trans hsum))
  intro hcontact
  have hh : |d|+|e| = P+L := by
    rcases hsum.eq_or_lt with h|h
    · exact h
    have hn := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hmax (hsub.trans_lt h)
    linarith only [hn,hcontact]
  have hf : B |e| = -B |d| := by
    rw [show |e| = P+L-|d| by linarith only [hh],B_flip]
  exact ed (by linarith only [ha,hf,bd,be])

end
end Hex5
