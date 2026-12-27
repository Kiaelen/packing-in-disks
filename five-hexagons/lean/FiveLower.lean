import FiveMark
import FiveCycle

/-! The radius lower bound, capacity and equality classification. -/
namespace Hex5
open Real

lemma marks_apart {n : ℕ} {r : ℝ} {W : Fin n → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) (i j : Fin n) (hne : i ≠ j) :
    cos ((M i).angle-(M j).angle) ≤ cos (2*π/5) :=
  ((M i).separation (M j) (disj i j hne)).1

theorem five_bound {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ R) (W : Fin n → Tile)
    (fits : ∀ i, Fits (W i) r)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    n ≤ 5 := by
  let M := fun i => Classical.choice (mark_exists hr hle (fits i))
  exact five_capacity (fun i => (M i).angle) (marks_apart disj M)

theorem five_lower {r : ℝ} (hr : 0 ≤ r) (W : Fin 5 → Tile)
    (fits : ∀ i, Fits (W i) r)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    R ≤ r := by
  rcases le_total R r with h|h
  · exact h
  let M := fun i => Classical.choice (mark_exists hr h (fits i))
  obtain ⟨j,hj,he⟩ := five_neighbor (fun i => (M i).angle) (marks_apart disj M) 0
  have hf := ((M 0).separation (M j) (disj _ _ hj)).2 he
  nlinarith only [hr,hf.1]

theorem five_fixed (W : Fin 5 → Tile) (fits : ∀ i, Fits (W i) R)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    ∃ f : Fin 5 → ℝ, (∀ i j, i ≠ j → cos (f i-f j) ≤ cos (2*π/5)) ∧
      ∀ i, (W i).body = {p | shell (X (f i) p-D) (Y (f i) p)} := by
  have hr : 0 ≤ R := by linarith [R_bounds.1]
  let M := fun i => Classical.choice (mark_exists hr le_rfl (fits i))
  refine ⟨fun i => (M i).angle,marks_apart disj M,fun i => ?_⟩
  obtain ⟨j,hj,he⟩ := five_neighbor (fun i => (M i).angle) (marks_apart disj M) i
  exact (((M i).separation (M j) (disj _ _ hj)).2 he).2

end Hex5
