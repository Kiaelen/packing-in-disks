import FiveUpper
import FiveLower
import FiveRadical

/-! Optimal radius, capacity and uniqueness for closed unit regular hexagons
with independent rotations and disjoint topological interiors. -/
namespace Hex5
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

theorem five_iff (o : ℝ × ℝ) (r : ℝ) :
    (∃ W : Fin 5 → Tile, Packing o r W) ↔ R ≤ r := by
  constructor
  · rintro ⟨W,h⟩
    exact five_lower h.1 _ (centered h).1 (centered h).2
  · intro h
    obtain ⟨W,hw,hd⟩ := five_upper
    have hr : 0 ≤ R := by linarith [R_bounds.1]
    have p : Packing 0 r W := by
      refine ⟨hr.trans h,?_,hd⟩
      intro i z hz
      simpa using (hw i z hz).trans (pow_le_pow_left₀ hr h 2)
    exact ⟨_,by simpa only [zero_add] using transport o p⟩

theorem least_radius (o : ℝ × ℝ) :
    IsLeast {r : ℝ | ∃ W : Fin 5 → Tile, Packing o r W} (√(7/2+√5/10+√(3+6/√5))) := by
  rw [← R_closed]
  exact ⟨(five_iff o R).mpr le_rfl,fun r h => (five_iff o r).mp h⟩

theorem capacity_bound {o : ℝ × ℝ} (p : Packing o r W) (e : r ≤ R) : n ≤ 5 :=
  five_bound p.1 e _ (centered p).1 (centered p).2

theorem exact_capacity (o : ℝ × ℝ) :
    IsGreatest {n : ℕ | ∃ W : Fin n → Tile, Packing o R W} 5 := by
  refine ⟨(five_iff o R).mpr le_rfl,?_⟩
  rintro n ⟨W,h⟩
  exact capacity_bound h le_rfl

/-- A common rotation and relabeling identify the actual five point sets
after translating the container to the origin. -/
theorem unique_packing {o : ℝ × ℝ} {W : Fin 5 → Tile} (p : Packing o R W) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5,
      ∀ z, z ∈ (W (σ i)).body ↔ z-o ∈ (radial (φ+2*π/5*(i.val:ℝ))).body := by
  obtain ⟨hf,hd⟩ := centered p
  obtain ⟨f,hs,hb⟩ := five_fixed _ hf hd
  obtain ⟨φ,σ,hσ⟩ := five_cycle f hs
  refine ⟨φ,σ,fun i z => ?_⟩
  have g := hb (σ i)
  have e : z ∈ (W (σ i)).body ↔ z-o ∈ (move (-o) (W (σ i))).body := by
    rw [move_mem,sub_neg_eq_add,sub_add_cancel]
  rw [e,g,mem_setOf_eq,radial_mem]
  simp only [X,Y,(hσ i).1,(hσ i).2]

end
end Hex5

#print axioms Hex5.five_lower
#print axioms Hex5.five_upper
#print axioms Hex5.five_fixed
#print axioms Hex5.five_iff
#print axioms Hex5.least_radius
#print axioms Hex5.exact_capacity
#print axioms Hex5.unique_packing
