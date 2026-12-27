import FiveNum
import FiveWorld

/-! The pentagonal construction credited to Maurizio Morandi. Each tile is
confined to its own sector of aperture 72 degrees. -/
namespace Hex5
noncomputable section
open Real Set

def radial (θ : ℝ) : Tile := ⟨world θ D 0, θ⟩

lemma radial_mem (θ : ℝ) (p : ℝ × ℝ) :
    p ∈ (radial θ).body ↔ shell (X θ p-D) (Y θ p) := by
  change shell (X θ (p-world θ D 0)) (Y θ (p-world θ D 0)) ↔ _
  rw [X_sub,Y_sub,X_world,Y_world,sub_zero]

lemma radial_fits (θ : ℝ) : Fits (radial θ) R := by
  intro p hp
  have H := shell_bounds ((radial_mem θ p).mp hp)
  have hd : 0 < D := by linarith [D_bounds.1]
  rw [← XY_sq θ]
  nlinarith only [H.2.2,mul_le_mul_of_nonneg_left (abs_le.mp H.1).2 hd.le,D_sq,h_sq]

lemma radial_interior (θ : ℝ) {p : ℝ × ℝ} (hp : p ∈ interior (radial θ).body) :
    D-h < X θ p := by
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let q := p-world θ (r/2) 0
  have hq : q ∈ Metric.ball p r := by
    have ht : 0 < r/2 := by linarith
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [q,Prod.fst_sub,Prod.snd_sub,Real.dist_eq,world,zero_mul,sub_zero,
      add_zero,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos ht]
    apply max_lt
    · nlinarith [abs_cos_le_one θ]
    · nlinarith [abs_sin_le_one θ]
  have he := (abs_le.mp (((radial_mem θ q).mp (inc hq)).1)).1
  rw [show X θ q = X θ p-r/2 by unfold q; rw [X_sub,X_world]] at he
  linarith

lemma contact_identity : sin (π/5)*(D-h) = cos (π/5)/2 := by
  rw [D_shift]
  have hpos := fifth_sin_pos
  field_simp

lemma sector (θ : ℝ) {p : ℝ × ℝ} (hp : p ∈ interior (radial θ).body) :
    0 < X θ p ∧ cos (π/5)^2*(p.1^2+p.2^2) < X θ p^2 := by
  let c := cos (π/5)
  let s := sin (π/5)
  let x := X θ p
  let y := Y θ p
  have hc : 0 < c := fifth_cos_pos
  have hs : 0 < s := fifth_sin_pos
  have ht : h*s > c/2 := by
    unfold s c
    nlinarith [h_precise.1,sin36_precise.1,cos36_precise.2]
  have ha : D-h < x := radial_interior θ hp
  have hx : 0 < x := by linarith [shift_precise.1]
  have he : h*|y| ≤ h+(x-D)/2 := by
    have he := (radial_mem θ p).mp (interior_subset hp)
    have hb : -(h:ℝ) ≤ (x-D)/2+h*y := (abs_le.mp he.2.1).1
    have hd : -(h:ℝ) ≤ (x-D)/2-h*y := (abs_le.mp he.2.2).1
    rcases le_total 0 y with h₁|h₁
    · rw [abs_of_nonneg h₁]; linarith
    · rw [abs_of_nonpos h₁]; linarith
  have hav : c*|y| < s*x := by
    have hg : s*(D-h)=c/2 := contact_identity
    apply (mul_lt_mul_iff_right₀ h_pos).mp
    linarith only [mul_lt_mul_of_pos_right ht (sub_pos.mpr ha),
      mul_le_mul_of_nonneg_left he hc.le,congrArg (h*·) hg]
  have ht2 := pow_lt_pow_left₀ hav (mul_nonneg hc.le (abs_nonneg y)) (by decide : 2 ≠ 0)
  rw [mul_pow,sq_abs,mul_pow] at ht2
  refine ⟨hx,?_⟩
  rw [← XY_sq θ]
  change c^2*(x^2+y^2) < x^2
  have hg : s^2+c^2 = 1 := sin_sq_add_cos_sq (π/5)
  linarith only [ht2,congrArg (· * x^2) hg]

lemma sum_sq_bound (θ η : ℝ) (p : ℝ × ℝ) :
    (X θ p+X η p)^2 ≤ (p.1^2+p.2^2)*(2+2*cos (θ-η)) := by
  have hc : (cos θ+cos η)^2+(sin θ+sin η)^2=2+2*cos (θ-η) := by
    rw [cos_sub]; linarith [sin_sq_add_cos_sq θ,sin_sq_add_cos_sq η]
  rw [← hc]
  unfold X
  linarith only [sq_nonneg (p.1*(sin θ+sin η)-p.2*(cos θ+cos η))]

lemma radial_disjoint {θ η : ℝ} (hs : cos (θ-η) ≤ cos (2*π/5)) :
    Disjoint (interior (radial θ).body) (interior (radial η).body) := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨ht,ht'⟩ := sector θ hp
  obtain ⟨he,he'⟩ := sector η hq
  rw [show 2*π/5=2*(π/5) by ring,cos_two_mul] at hs
  have h1 := sum_sq_bound θ η p
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ p.1^2+p.2^2 by positivity)
  rcases le_total (X θ p) (X η p) with h|h
  · have e : 2*X θ p ≤ X θ p + X η p := by linarith
    linarith only [h1,h2,ht',pow_le_pow_left₀ (by positivity) e 2]
  · have e : 2*X η p ≤ X θ p + X η p := by linarith
    linarith only [h1,h2,he',pow_le_pow_left₀ (by positivity) e 2]

def ray (i : Fin 5) : ℝ := 2*π/5 * (i.val:ℝ)

lemma order_rays {i j : Fin 5} (hij : i < j) : cos (ray j-ray i) ≤ cos (2*π/5) := by
  have bound : 1 ≤ j.val-i.val ∧ j.val-i.val ≤ 4 := by omega
  rw [ray,ray,← mul_sub,← Nat.cast_sub (le_of_lt hij : i.val ≤ j.val)]
  have h2 : cos (4*π/5) ≤ cos (2*π/5) := by
    rw [fifth_second_cos,fifth_cos]
    linarith [sqrt_nonneg (5:ℝ)]
  let k := j.val-i.val
  change cos (2*π/5*(k:ℝ)) ≤ _
  have hlo : 1 ≤ k := bound.1
  have hhi : k ≤ 4 := bound.2
  interval_cases k
  · norm_num
  · norm_num
    rw [show 2*π/5*2=4*π/5 by ring]
    exact h2
  · norm_num
    rw [show 2*π/5*3=2*π-4*π/5 by ring, cos_two_pi_sub]; exact h2
  · norm_num
    rw [show 2*π/5*4=2*π-2*π/5 by ring, cos_two_pi_sub]

lemma ray_sep {i j : Fin 5} (hne : i ≠ j) : cos (ray i-ray j) ≤ cos (2*π/5) := by
  rcases lt_or_gt_of_ne hne with hij|hij
  · rw [← cos_neg,neg_sub]; exact order_rays hij
  exact order_rays hij

theorem five_upper : ∃ W : Fin 5 → Tile, (∀ i, Fits (W i) R) ∧
    ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body) :=
  ⟨fun i => radial (ray i),fun _ => radial_fits _,fun _ _ h => radial_disjoint (ray_sep h)⟩

end
end Hex5
#print axioms Hex5.five_upper
