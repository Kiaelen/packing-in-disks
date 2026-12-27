import HexAngle
import HWorldSep
import HWorldExact

/-! Each tile receives a direction, with a bound for every separating normal. -/
namespace Hex4
noncomputable section
open Real

structure Mark (w : Tile) (r : ℝ) where
  x : ℝ
  y : ℝ
  A : ℝ
  θ : ℝ
  ε : ℝ
  parity : ε = 1 ∨ ε = -1
  arc : Arc A y
  inDisk : (x+h)^2+(y+1/2)^2 ≤ r^2
  body : ∀ p, p ∈ w.body ↔ shell (X θ p - x) (ε*Y θ p - y)
  projection : ∀ a, low w a ≤ D-h ∧
      (h-D ≤ low w a → ∃ t : ℝ,
        cos (a-(θ+ε*shift A y)) = cos (ε*(t-shift A y)) ∧
        sin (a-(θ+ε*shift A y)) = sin (ε*(t-shift A y)) ∧
        Sharp x A y t (low w a))

lemma mark_exists {w : Tile} {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hf : Fits w r) : Nonempty (Mark w r) := by
  obtain ⟨x,y,θ,ε,hε,hy,hc,hv,hb,hn⟩ := canonical_exact hf
  have hv' := hv.trans (pow_le_pow_left₀ hr hR 2)
  obtain ⟨A,hx,a⟩ := reach_arc hy hc hv'
  refine ⟨⟨x,y,A,θ,ε,hε,a,hv,hb,?_⟩⟩
  intro m
  obtain ⟨t,ht,ht',hc',hs',hl,h₁,h₂⟩ := hn m
  refine ⟨by linarith only [hl,center_dot_le hy hc hv' t],fun hp =>
    ⟨t,?_,?_,angle_bound a hx hc hp ht ht' hl h₁ h₂⟩⟩
  · rw [← sub_sub, hc']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.cos_neg]
  · rw [← sub_sub, hs']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.sin_neg]

namespace Mark
variable {w v : Tile} {r : ℝ}

def angle (m : Mark w r) : ℝ := m.θ + m.ε*shift m.A m.y

def Hit (m : Mark w r) (d : ℝ) : Prop :=
  m.x = m.A ∧ ∃ t, Special m.A m.y t ∧ d = m.ε*(t-shift m.A m.y)

lemma hit_lower (m : Mark w r) {d : ℝ} (hh : m.Hit d) (hr : 0 ≤ r) : R ≤ r := by
  have hi := m.inDisk
  rw [hh.1,m.arc.eq] at hi
  nlinarith only [hi,hr]

lemma bound (m : Mark w r) (a : ℝ) (hp : h-D ≤ low w a) :
    ∃ d, cos (a-m.angle) = cos d ∧ sin (a-m.angle) = sin d ∧
    low w a + K*|d| ≤ 3*q ∧ (low w a + K*|d| = 3*q → m.Hit d) := by
  obtain ⟨t,hc,hs,ht⟩ := (m.projection a).2 hp
  refine ⟨_,hc,hs,?_⟩
  have he : |m.ε| = 1 := by rcases m.parity with he|he <;> rw [he] <;> norm_num
  rw [abs_mul,he,one_mul]
  refine ⟨ht.1,fun hh => ?_⟩
  exact ⟨(ht.2 hh).1,t,(ht.2 hh).2,rfl⟩

lemma gap (m : Mark w r) (n : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body)) :
    ∃ d e : ℝ, cos (m.angle-n.angle) = -cos (e-d) ∧
      sin (m.angle-n.angle) = -sin (e-d) ∧ |d|+|e| ≤ π/2 ∧
      (|d|+|e| = π/2 → m.Hit d ∧ n.Hit e) := by
  obtain ⟨a,ha⟩ := separate w v hd
  obtain ⟨d,cd,sd,bd,hd'⟩ := m.bound a
    (by linarith only [ha,(n.projection (a+π)).1])
  obtain ⟨e,ce,se,be,he'⟩ := n.bound (a+π)
    (by linarith only [ha,(m.projection a).1])
  have he : a+π-n.angle-(a-m.angle) = m.angle-n.angle+π := by ring
  refine ⟨d,e,?_,?_,?_,?_⟩
  · rw [Real.cos_sub e d,← ce,← cd,← se,← sd,← Real.cos_sub,he,
      Real.cos_add_pi,neg_neg]
  · rw [Real.sin_sub e d,← ce,← cd,← se,← sd,← Real.sin_sub,he,
      Real.sin_add_pi,neg_neg]
  · apply (mul_le_mul_iff_right₀ K_pos).mp
    linarith only [ha,bd,be,K_pi]
  · intro hh
    have he'': K*(|d|+|e|) = K*(π/2) := by rw [hh]
    exact ⟨hd' (by linarith only [ha,bd,be,K_pi,he'']),
      he' (by linarith only [ha,bd,be,K_pi,he''])⟩

lemma apart (m : Mark w r) (n : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body)) :
    cos (m.angle-n.angle) ≤ 0 := by
  obtain ⟨d,e,hc,_,hb,_⟩ := m.gap n hd
  rw [hc,neg_nonpos]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [hb,le_abs_self d,neg_le_abs e])
    (by linarith only [hb,neg_le_abs d,le_abs_self e])

lemma right_angle (m : Mark w r) (n : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body))
    (h : cos (m.angle-n.angle) = 0) :
    ∃ d e : ℝ, m.Hit d ∧ n.Hit e ∧ |d|+|e| = π/2 ∧
      (sin (m.angle-n.angle) = 1 → 0 ≤ d ∧ e ≤ 0) ∧
      (sin (m.angle-n.angle) = -1 → d ≤ 0 ∧ 0 ≤ e) := by
  obtain ⟨d,e,hc,hs,hb,hh⟩ := m.gap n hd
  have he : e-d = -(π/2) ∨ e-d = π/2 := by
    have hl : -(π/2) ≤ e-d := by linarith only [hb,le_abs_self d,neg_le_abs e]
    have hu : e-d ≤ π/2 := by linarith only [hb,neg_le_abs d,le_abs_self e]
    rcases hl.eq_or_lt with ht|ht
    · exact Or.inl ht.symm
    rcases hu.eq_or_lt with ht'|ht'
    · exact Or.inr ht'
    linarith only [h,hc,Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨ht,ht'⟩)]
  have hbe : |d|+|e| = π/2 := by
    rcases he with he|he <;> linarith only [hb,he,le_abs_self d,neg_le_abs d,
      le_abs_self e,neg_le_abs e]
  refine ⟨d,e,(hh hbe).1,(hh hbe).2,hbe,?_,?_⟩
  · intro hs'
    rcases he with he|he
    · constructor <;> linarith only [hbe,he,le_abs_self d,neg_le_abs d,
        le_abs_self e,neg_le_abs e]
    rw [he,Real.sin_pi_div_two] at hs
    linarith only [hs,hs']
  · intro hs'
    rcases he with he|he
    · rw [he,Real.sin_neg,Real.sin_pi_div_two] at hs
      linarith only [hs,hs']
    constructor <;> linarith only [hbe,he,le_abs_self d,neg_le_abs d,
      le_abs_self e,neg_le_abs e]

end Mark
end
end Hex4
