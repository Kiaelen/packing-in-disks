import HWorld

/-! The construction credited to Maurizio Morandi. All four tiles are parallel.
The four diagonal contacts occur on the common supporting lines. -/
namespace Hex4
open Real Set
noncomputable section

def upright (x y : ℝ) : Tile := ⟨(x,y),0⟩

lemma at_upright (x y : ℝ) (z : ℝ × ℝ) :
    z ∈ (upright x y).body ↔ shell (z.1-x) (z.2-y) := by
  change shell (X 0 (z-(x,y))) (Y 0 (z-(x,y))) ↔ _
  simp [X,Y]

lemma interior_upright {x y : ℝ} {z : ℝ × ℝ} (hz : z ∈ interior (upright x y).body) :
    |z.1-x| < h ∧ |z.2-y| ≤ 1 ∧
    |(z.1-x)/2 + h*(z.2-y)| < h ∧ |(z.1-x)/2 - h*(z.2-y)| < h := by
  have hy := (shell_bounds ((at_upright _ _ _).mp (interior_subset hz))).2.1
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have perturb (b : ℝ) (hb : |b| < r) : shell (z.1+b-x) (z.2-y) := by
    have e : (z.1+b,z.2) ∈ Metric.ball z r := by
      rw [Metric.mem_ball,Prod.dist_eq]
      simp only [Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero]
      exact max_lt hb hr
    exact (at_upright x y (z.1+b,z.2)).mp (inc e)
  obtain ⟨a₁,a₂,a₃⟩ := perturb (r/2) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨b₁,b₂,b₃⟩ := perturb (-r/2) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  refine ⟨?_,hy,?_,?_⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith only [hr,(abs_le.mp a₁).2,(abs_le.mp a₂).2,(abs_le.mp a₃).2,
      (abs_le.mp b₁).1,(abs_le.mp b₂).1,(abs_le.mp b₃).1]

def construction : Fin 4 → Tile :=
  ![upright D 0,upright 0 (1-R),upright (-D) 0,upright 0 (R-1)]

lemma construction_fits (i : Fin 4) : Fits (construction i) R := by
  intro p hp
  have r : 0 ≤ R-1 := by linarith [R_bounds.1]
  fin_cases i
  · have e := shell_bounds ((at_upright D 0 p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.1).2 D_pos.le,D_sq,h_sq]
  · have e := shell_bounds ((at_upright 0 (1-R) p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.2.1).1 r]
  · have e := shell_bounds ((at_upright (-D) 0 p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.1).1 D_pos.le,D_sq,h_sq]
  · have e := shell_bounds ((at_upright 0 (R-1) p).mp hp)
    nlinarith only [e.2.2,mul_le_mul_of_nonneg_left (abs_le.mp e.2.1).2 r]

def ux : Fin 4 → ℝ := ![D,0,-D,0]
def uy : Fin 4 → ℝ := ![0,1-R,0,R-1]

lemma construction_at (i : Fin 4) : construction i = upright (ux i) (uy i) := by
  fin_cases i <;> rfl

lemma distances (i j : Fin 4) (hne : i ≠ j) :
    2*h ≤ |ux i - ux j| ∨ 2 < |uy i - uy j| ∨
    2*h ≤ |(ux i - ux j)/2 + h*(uy i - uy j)| ∨
    2*h ≤ |(ux i - ux j)/2 - h*(uy i - uy j)| := by
  have g : h ≤ D := by linarith [h_bounds.2,D_bounds.1]
  have r : 2 < R := by linarith [R_bounds.1]
  by_contra! hbad
  obtain ⟨hx,hy,ha,hb⟩ := hbad
  rw [abs_lt] at hx ha hb
  rw [abs_le] at hy
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals
    simp [ux,uy] at hx hy ha hb
    linarith only [g,r,contact,hx,hy,ha,hb]

lemma construction_disjoint (i j : Fin 4) (hne : i ≠ j) :
    Disjoint (interior (construction i).body) (interior (construction j).body) := by
  rw [construction_at i,construction_at j,Set.disjoint_left]
  intro z ei ej
  obtain ⟨h₁,h₂,h₃,h₄⟩ := interior_upright ei
  obtain ⟨g₁,g₂,g₃,g₄⟩ := interior_upright ej
  rw [abs_lt] at h₁ h₃ h₄ g₁ g₃ g₄
  rw [abs_le] at h₂ g₂
  rcases distances i j hne with e|e|e|e
  · exact (not_lt.mpr e) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · exact (not_le.mpr e) (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact (not_lt.mpr e) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · exact (not_lt.mpr e) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem four_upper :
    ∃ W : Fin 4 → Tile, (∀ i, Fits (W i) R) ∧
      ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body) :=
  ⟨construction,construction_fits,construction_disjoint⟩

#print axioms four_upper
end
end Hex4

