import HexLower
import HModel

/-! Equality in the angular bounds forces the two extremal center types. -/
namespace Hex4
open Real
namespace Mark
variable {w v : Tile} {r : ℝ}

def Fixed (m : Mark w r) : Prop :=
  m.x = m.A ∧ ((m.x = D ∧ m.y = 0) ∨ (m.x = h*(R-1) ∧ m.y = (R-1)/2))

lemma fixed_of_hit (m : Mark w r) {d : ℝ} (hh : m.Hit d)
    (hs : m.ε*d ≤ 0) : m.Fixed := by
  obtain ⟨hx,t,ht,hd⟩ := hh
  refine ⟨hx,?_⟩
  rw [hx]
  rcases ht with ht|⟨_,ht⟩|⟨_,ht⟩
  · rw [hd,ht,← mul_assoc,← pow_two,
      show m.ε^2 = 1 by rcases m.parity with he|he <;> rw [he] <;> norm_num] at hs
    linarith only [hs,m.arc.shift_range.2,Real.pi_pos]
  · exact Or.inr ht
  · exact Or.inl ht

lemma fixed_of_two (m : Mark w r) {d e : ℝ} (hd : m.Hit d) (he : m.Hit e)
    (hp : 0 ≤ d) (hn : e ≤ 0) : m.Fixed := by
  rcases m.parity with hs|hs
  · exact m.fixed_of_hit he (by rw [hs,one_mul]; exact hn)
  · exact m.fixed_of_hit hd (by rw [hs,neg_one_mul]; linarith)

lemma fixed_body (m : Mark w r) (hf : m.Fixed) :
    w.body = Model m.angle (decide (m.y=0)) := by
  unfold angle
  rw [← hf.1]
  exact model_eq m.parity m.body hf.2

lemma hit_size (m : Mark w r) (hf : m.Fixed) {d : ℝ} (hh : m.Hit d) :
    |d| = if m.y = 0 then π/3 else π/6 := by
  obtain ⟨hx,t,ht,hd⟩ := hh
  rw [hd,abs_mul,show |m.ε| = 1 by rcases m.parity with he|he <;> rw [he] <;> norm_num,
    one_mul,← hx]
  rw [← hx] at ht
  have hr : 0 < (R-1)/2 := by linarith [R_bounds.1]
  rcases hf.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [if_pos h₂,h₁,h₂,show shift D 0 = 0 by simp [shift], sub_zero]
    rcases ht with ht|⟨_,_,ht⟩|⟨ht,_,_⟩
    · rw [ht,abs_of_pos (by positivity : 0 < π/3)]
    · linarith only [ht,hr,h₂]
    · rw [ht,abs_neg,abs_of_pos (by positivity : 0 < π/3)]
  have hs : shift (h*(R-1)) ((R-1)/2) = π/6 := by
    apply mul_left_cancel₀ K_pos.ne'
    rw [shift_mul]
    linarith only [contact,K_pi,q_identity]
  rw [if_neg (by linarith only [h₂,hr] : m.y ≠ 0),h₁,h₂,hs]
  rcases ht with ht|⟨ht,_,_⟩|⟨_,_,ht⟩
  · rw [ht,show π/3-π/6 = π/6 by ring,abs_of_pos (by positivity : 0 < π/6)]
  · rw [ht,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < π/6)]
  · linarith only [ht,h₂,hr]

lemma opposite_types (m : Mark w r) (n : Mark v r) (hm : m.Fixed) (hn : n.Fixed)
    (hd : Disjoint (interior w.body) (interior v.body))
    (hc : cos (m.angle-n.angle) = 0) : m.y = 0 ↔ n.y ≠ 0 := by
  obtain ⟨_,_,hi,hj,he,_⟩ := m.right_angle n hd hc
  rw [m.hit_size hm hi,n.hit_size hn hj] at he
  split_ifs at he with h₁ h₂ h₂
  · linarith [Real.pi_pos]
  · exact iff_of_true h₁ h₂
  · exact iff_of_false h₁ (not_not.mpr h₂)
  · linarith [Real.pi_pos]

end Mark

lemma all_fixed {r : ℝ} {W : Fin 4 → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) (i : Fin 4) : (M i).Fixed := by
  obtain ⟨σ,h0,c1,s1,_,_,c3,s3⟩ := (marks_apart disj M).cycle i
  have h1 : i ≠ σ 1 := by rw [← h0]; exact σ.injective.ne (by decide)
  have h3 : i ≠ σ 3 := by rw [← h0]; exact σ.injective.ne (by decide)
  obtain ⟨_,_,hd,_,_,hs,_⟩ := (M i).right_angle (M (σ 1)) (disj _ _ h1) c1
  obtain ⟨_,_,he,_,_,_,ht⟩ := (M i).right_angle (M (σ 3)) (disj _ _ h3) c3
  exact (M i).fixed_of_two hd he (hs s1).1 (ht s3).1

lemma horizontal_exists {r : ℝ} {W : Fin 4 → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) : ∃ i, (M i).y = 0 := by
  obtain ⟨σ,h0,hc,_⟩ := (marks_apart disj M).cycle 0
  have hn : 0 ≠ σ 1 := by rw [← h0]; exact σ.injective.ne (by decide)
  have ho := (M 0).opposite_types (M (σ 1)) (all_fixed disj M _) (all_fixed disj M _)
    (disj _ _ hn) hc
  by_cases h : (M (σ 1)).y = 0
  · exact ⟨σ 1,h⟩
  · exact ⟨0,ho.mpr h⟩

end Hex4
