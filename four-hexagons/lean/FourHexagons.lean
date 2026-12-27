import HexUpper
import HexUnique
import HCapacity

/-! Optimal radius, capacity and uniqueness for closed unit regular hexagons
with independent rotations and disjoint topological interiors. -/
namespace Hex4
open Real Set
noncomputable section
variable {n : ℕ} {r : ℝ} {W : Fin n → Tile}

/-- A physical packing, with arbitrary disk center. -/
def Packing (o : ℝ × ℝ) (r : ℝ) (W : Fin n → Tile) : Prop :=
  0 ≤ r ∧
  (∀ i, ∀ z ∈ (W i).body, (z.1-o.1)^2 + (z.2-o.2)^2 ≤ r^2) ∧
  ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)

def move (p : ℝ × ℝ) (w : Tile) : Tile := ⟨w.c + p,w.θ⟩

lemma move_mem (p : ℝ × ℝ) (w : Tile) (z : ℝ × ℝ) :
    z ∈ (move p w).body ↔ z-p ∈ w.body := by
  have e : z-(w.c+p) = z-p-w.c := by abel
  simp only [Tile.body,mem_setOf_eq,move,e]

lemma unmove_inside (p : ℝ × ℝ) (w : Tile) {z : ℝ × ℝ}
    (e : z ∈ interior (move p w).body) : z-p ∈ interior w.body := by
  refine mem_interior.mpr ⟨(fun q => q+p) ⁻¹' interior (move p w).body,?_,
    isOpen_interior.preimage (continuous_id.add continuous_const),?_⟩
  · intro q h
    have h' : q+p ∈ (move p w).body := interior_subset h
    simpa using (move_mem p w (q+p)).mp h'
  · simpa only [Set.mem_preimage,sub_add_cancel] using e

lemma transport {o : ℝ × ℝ} (p : ℝ × ℝ) (h : Packing o r W) :
    Packing (o+p) r (fun i => move p (W i)) := by
  refine ⟨h.1,?_,?_⟩
  · intro i z hz
    have e := h.2.1 i (z-p) ((move_mem p (W i) z).mp hz)
    simp only [Prod.fst_sub,Prod.snd_sub] at e
    simp only [Prod.fst_add,Prod.snd_add]
    convert e using 1
    ring
  · intro i j hij
    rw [Set.disjoint_left]
    intro z ei ej
    exact Set.disjoint_left.mp (h.2.2 i j hij) (unmove_inside p _ ei) (unmove_inside p _ ej)

lemma centered {o : ℝ × ℝ} (h : Packing o r W) :
    (∀ i, Fits (move (-o) (W i)) r) ∧
    ∀ i j, i ≠ j → Disjoint (interior (move (-o) (W i)).body)
      (interior (move (-o) (W j)).body) := by
  have e := transport (-o) h
  rw [add_neg_cancel] at e
  refine ⟨?_,e.2.2⟩
  intro i z hz
  simpa using e.2.1 i z hz

theorem four_iff (o : ℝ × ℝ) (r : ℝ) :
    (∃ W : Fin 4 → Tile, Packing o r W) ↔ R ≤ r := by
  constructor
  · rintro ⟨W,h⟩
    exact four_lower h.1 _ (centered h).1 (centered h).2
  · intro h
    obtain ⟨W,hw,hd⟩ := four_upper
    have p : Packing 0 r W := by
      refine ⟨R_pos.le.trans h,?_,hd⟩
      intro i z hz
      simpa using (hw i z hz).trans (pow_le_pow_left₀ R_pos.le h 2)
    exact ⟨_,by simpa only [zero_add] using transport o p⟩

theorem least_radius (o : ℝ × ℝ) :
    IsLeast {r : ℝ | ∃ W : Fin 4 → Tile, Packing o r W} ((21 - Real.sqrt 145)/4) := by
  exact ⟨(four_iff o R).mpr le_rfl,fun r h => (four_iff o r).mp h⟩

theorem capacity_bound {o : ℝ × ℝ} (p : Packing o r W) (e : r ≤ R) : n ≤ 4 := by
  obtain ⟨hf,hd⟩ := centered p
  let M := fun i => Classical.choice (mark_exists p.1 e (hf i))
  exact direction_bound (fun i => (M i).angle) (fun i j hij => (M i).apart (M j) (hd i j hij))

theorem exact_capacity (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | ∃ W : Fin n → Tile, Packing o R W} 4 := by
  refine ⟨(four_iff o R).mpr le_rfl,?_⟩
  rintro n ⟨W,h⟩
  exact capacity_bound h le_rfl

/-- Equality of the four actual point sets after recentering, a common
rotation and relabeling. The two model types alternate around the disk. -/
theorem unique_packing {o : ℝ × ℝ} {W : Fin 4 → Tile} (p : Packing o R W) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 4),
      (∀ z, z ∈ (W (σ 0)).body ↔ z-o ∈ Model φ true) ∧
      (∀ z, z ∈ (W (σ 1)).body ↔ z-o ∈ Model (φ-π/2) false) ∧
      (∀ z, z ∈ (W (σ 2)).body ↔ z-o ∈ Model (φ+π) true) ∧
      (∀ z, z ∈ (W (σ 3)).body ↔ z-o ∈ Model (φ+π/2) false) := by
  obtain ⟨hf,hd⟩ := centered p
  obtain ⟨φ,σ,h₀,h₁,h₂,h₃⟩ := four_unique _ hf hd
  refine ⟨φ,σ,?_,?_,?_,?_⟩
  all_goals
    intro z
    first | rw [← h₀] | rw [← h₁] | rw [← h₂] | rw [← h₃]
    rw [move_mem,sub_neg_eq_add,sub_add_cancel]

end
end Hex4

#print axioms Hex4.four_lower
#print axioms Hex4.four_upper
#print axioms Hex4.four_unique
#print axioms Hex4.four_iff
#print axioms Hex4.least_radius
#print axioms Hex4.exact_capacity
#print axioms Hex4.unique_packing

