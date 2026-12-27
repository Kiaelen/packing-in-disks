import Geometric

/-! World-coordinate statements for twelve freely translated and rotated
unit squares in a closed Euclidean disk. The disk center is arbitrary, and
the radius here is the actual radius. -/
namespace Twelve
noncomputable section
open Rigid

/-- Membership in the closed unit square of center c and angle θ. -/
def worldClosed (c : Point) (θ : ℝ) (p : Point) : Prop :=
  |(frame θ (p-c)).1| ≤ 1/2 ∧ |(frame θ (p-c)).2| ≤ 1/2

/-- Membership in its interior. -/
def worldInside (c : Point) (θ : ℝ) (p : Point) : Prop :=
  |(frame θ (p-c)).1| < 1/2 ∧ |(frame θ (p-c)).2| < 1/2

/-- Every closed square is contained in the disk about d, and no two
interiors intersect. The centers and angles are arbitrary functions of i. -/
def WorldPacking (d : Point) (c : Fin 12 → Point) (θ : Fin 12 → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧
  (∀ i z, worldClosed (c i) (θ i) z → norm2 (z-d) ≤ R^2) ∧
  ∀ i j, i ≠ j → ∀ z, worldInside (c i) (θ i) z → ¬ worldInside (c j) (θ j) z

/-- Encode a world square by its center in a frame parallel to its sides,
with origin at the disk center. -/
def relativeSquare (d c : Point) (θ : ℝ) : Square :=
  ⟨(frame θ (c-d)).1, (frame θ (c-d)).2, θ⟩

lemma world_frame (d c : Point) (θ : ℝ) (z : Point) :
    frame θ (z-c) = frame θ (z-d) - frame θ (c-d) := by
  rw [← frame_sub]
  congr 1
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

lemma worldClosed_relative (d c : Point) (θ : ℝ) (z : Point) :
    worldClosed c θ z ↔ (relativeSquare d c θ).closed (z-d) := by
  rw [worldClosed, world_frame d]
  rfl

lemma worldInside_relative (d c : Point) (θ : ℝ) (z : Point) :
    worldInside c θ z ↔ (relativeSquare d c θ).inside (z-d) := by
  rw [worldInside, world_frame d]
  rfl

lemma relative_center_inverse (d : Point) (q : Square) :
    relativeSquare d (center q + d) q.θ = q := by
  rw [relativeSquare, add_sub_cancel_right, local_center]

theorem world_packing_iff {d : Point} {c : Fin 12 → Point} {θ : Fin 12 → ℝ} {R : ℝ} :
    WorldPacking d c θ R ↔ 0 ≤ R ∧ Packing (fun i => relativeSquare d (c i) (θ i)) (R^2) := by
  constructor
  · intro p
    refine ⟨p.1, ?_, ?_⟩
    · intro i z hz
      have h := p.2.1 i (z+d)
      rw [worldClosed_relative d, add_sub_cancel_right] at h
      exact h hz
    · intro i j hij z hi hj
      have h := p.2.2 i j hij (z+d)
      rw [worldInside_relative d, worldInside_relative d, add_sub_cancel_right] at h
      exact h hi hj
  · rintro ⟨hR,p⟩
    refine ⟨hR, ?_, ?_⟩
    · intro i z hz
      exact p.1 i _ ((worldClosed_relative d _ _ _).mp hz)
    · intro i j hij z hi hj
      exact p.2 i j hij _ ((worldInside_relative d _ _ _).mp hi)
        ((worldInside_relative d _ _ _).mp hj)

/-- The two parameterizations describe exactly the same feasible radii. -/
theorem world_feasible_iff (d : Point) (R : ℝ) :
    (∃ c θ, WorldPacking d c θ R) ↔ 0 ≤ R ∧ feasible (R^2) := by
  constructor
  · rintro ⟨c,θ,p⟩
    obtain ⟨hR,h⟩ := world_packing_iff.mp p
    exact ⟨hR,_,h⟩
  · rintro ⟨hR,Q,p⟩
    refine ⟨fun i => center (Q i) + d, fun i => (Q i).θ, world_packing_iff.mpr ⟨hR,?_⟩⟩
    simpa only [relative_center_inverse] using p

theorem world_upper (d : Point) : ∃ c θ, WorldPacking d c θ (Real.sqrt 5) := by
  refine (world_feasible_iff d _).mpr ⟨Real.sqrt_nonneg _,?_⟩
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  exact feasible_five

/-- The least radius of a disk with any prescribed center. -/
theorem world_least (B : Bounds) (d : Point) :
    IsLeast {R : ℝ | ∃ c θ, WorldPacking d c θ R} (Real.sqrt 5) := by
  refine ⟨world_upper d, ?_⟩
  intro R h
  obtain ⟨hR,hf⟩ := (world_feasible_iff d R).mp h
  exact Real.sqrt_le_iff.mpr ⟨hR,(optimum_of_bounds B).2 hf⟩

/-- After translation of the disk center to the origin, one rotation and
one relabeling identify every optimal square with its cell of the cross. -/
theorem world_unique (B : Bounds) {d : Point} {c : Fin 12 → Point} {θ : Fin 12 → ℝ}
    (p : WorldPacking d c θ (Real.sqrt 5)) :
    ∃ t : ℝ, ∃ σ : Equiv.Perm (Fin 12), ∀ i z,
      (worldClosed (c i) (θ i) z ↔ (cross (σ i)).closed (frame t (z-d))) ∧
      (worldInside (c i) (θ i) z ↔ (cross (σ i)).inside (frame t (z-d))) := by
  obtain ⟨_,h⟩ := world_packing_iff.mp p
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at h
  obtain ⟨t,σ,e⟩ := rigidity_both h (classified B h)
  exact ⟨t,σ,fun i z => ⟨(worldClosed_relative d _ _ _).trans (e i (z-d)).1,
    (worldInside_relative d _ _ _).trans (e i (z-d)).2⟩⟩

#print axioms world_feasible_iff
#print axioms world_upper
#print axioms world_least
#print axioms world_unique
end
end Twelve
