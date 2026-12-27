import HexMark
import HexCycle

/-! The sharp lower bound, with arbitrary independent rotations allowed. -/
namespace Hex4
open Real

lemma marks_apart {r : ℝ} {W : Fin 4 → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) : Apart (fun i => (M i).angle) :=
  fun i j hij => (M i).apart (M j) (disj i j hij)

theorem four_lower {r : ℝ} (hr : 0 ≤ r) (W : Fin 4 → Tile)
    (fits : ∀ i, Fits (W i) r)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    R ≤ r := by
  rcases le_total R r with h|h
  · exact h
  let M := fun i => Classical.choice (mark_exists hr h (fits i))
  obtain ⟨σ,h0,hc,_⟩ := (marks_apart disj M).cycle 0
  have hn : 0 ≠ σ 1 := by rw [← h0] ; exact σ.injective.ne (by decide)
  obtain ⟨_,_,hh,_⟩ := (M 0).right_angle (M (σ 1)) (disj _ _ hn) hc
  exact (M 0).hit_lower hh hr

end Hex4
