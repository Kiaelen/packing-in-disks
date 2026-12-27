import HWorldFrame

/-! Express a contained tile in a canonical frame. The sign records whether
we reflected the second body coordinate. All projection bounds refer to
the original world direction. -/

namespace Hex4
open Real Set
noncomputable section

private lemma shell_disk {x y : ℝ} (he : x^2 + y^2 ≤ h^2) : shell x y := by
  have hp : (x/2+h*y)^2 + (-h*x+y/2)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*h_sq
  have hm : (x/2-h*y)^2 + (h*x+y/2)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*h_sq
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) h_pos.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (-h*x+y/2)]) h_pos.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (h*x+y/2)]) h_pos.le⟩

private lemma shell_corner {x y : ℝ} (hx : |x| ≤ h) (hy : |y| ≤ 1/2) : shell x y := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  obtain ⟨hl',hu'⟩ := abs_le.mp hx
  have h₁ := mul_le_mul_of_nonneg_left hl h_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hu h_pos.le
  exact ⟨hx,abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma low_at {w : Tile} {θ x y : ℝ}
    (hb : (Tile.mk w.c θ).body = w.body) (a : ℝ) (hs : shell x y) :
    low w a ≤ X a w.c + x*cos (a-θ) + y*sin (a-θ) := by
  have hp := mem_world (Tile.mk w.c θ) hs
  rw [hb] at hp
  have ht := low_le w a hp
  change low w a ≤ X a (w.c + world θ x y) at ht
  rw [X_add, X_turn θ a (world θ x y), X_world, Y_world] at ht
  exact ht.trans_eq (by ring)

private lemma low_support {w : Tile} {θ : ℝ}
    (hb : (Tile.mk w.c θ).body = w.body) (a : ℝ) :
    low w a ≤ X a w.c - h ∧
    low w a ≤ X a w.c - (h*cos (a-θ)+|sin (a-θ)|/2) ∧
    low w a ≤ X a w.c - |sin (a-θ)| := by
  have hh : |-h| ≤ h := by rw [abs_neg, abs_of_pos h_pos]
  have hu := low_at hb a (shell_corner hh (by norm_num : |(1/2:ℝ)| ≤ 1/2))
  have hd := low_at hb a (shell_corner hh (by norm_num : |(-1/2:ℝ)| ≤ 1/2))
  have hv := low_at hb a (show shell 0 1 by simp [shell,h_pos.le,abs_of_pos h_pos])
  have hw := low_at hb a (show shell 0 (-1) by simp [shell,h_pos.le,abs_of_pos h_pos])
  constructor
  · have hs : shell (-h*cos (a-θ)) (-h*sin (a-θ)) := by
      apply shell_disk
      exact le_of_eq (by linear_combination h^2 * sin_sq_add_cos_sq (a-θ))
    have hl := low_at hb a hs
    linear_combination hl - h * sin_sq_add_cos_sq (a-θ)
  · rcases le_total 0 (sin (a-θ)) with h₁|h₁
    · rw [abs_of_nonneg h₁]
      constructor <;> linarith
    · rw [abs_of_nonpos h₁]
      constructor <;> linarith

private lemma signed_angle (z : ℝ) {ε : ℝ} (hε : ε=1 ∨ ε= -1) :
    ∃ t : ℝ, -π ≤ t ∧ t ≤ π ∧ cos t = cos z ∧ sin t = ε*sin z ∧
      (∀ s : ℝ, cos (z-ε*s) = cos (t-s)) ∧ (∀ s : ℝ, sin (z-ε*s) = ε*sin (t-s)) := by
  obtain ⟨n,⟨hl,hu⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (show (0:ℝ) < 2*π by positivity) (ε*z) (-π)
  rw [zsmul_eq_mul] at hl hu
  refine ⟨ε*z - (n:ℝ)*(2*π),hl,by linarith,?_,?_,?_,?_⟩
  · rw [cos_sub_int_mul_two_pi]
    rcases hε with rfl|rfl <;> simp
  · rw [sin_sub_int_mul_two_pi]
    rcases hε with rfl|rfl <;> simp
  · intro s
    rw [sub_right_comm (ε*z) ((n:ℝ)*(2*π)), cos_sub_int_mul_two_pi]
    rcases hε with rfl|rfl
    · simp
    · rw [show -1*z-s = -(z- -1*s) by ring, cos_neg]
  · intro s
    rw [sub_right_comm (ε*z) ((n:ℝ)*(2*π)), sin_sub_int_mul_two_pi]
    rcases hε with rfl|rfl
    · simp
    · rw [show -1*z-s = -(z- -1*s) by ring, sin_neg]
      ring

private lemma shell_reflect {ε : ℝ} (hε : ε=1 ∨ ε= -1) (x y : ℝ) :
    shell x (ε*y) ↔ shell x y := by
  rcases hε with rfl|rfl
  · rw [one_mul]
  · rw [neg_one_mul, shell, shell, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    exact and_congr_right (fun _ => and_comm)

theorem canonical_exact {w : Tile} {r : ℝ} (hf : Fits w r) :
    ∃ x y θ ε : ℝ, (ε=1 ∨ ε= -1) ∧ 0 ≤ y ∧ 2*h*y ≤ x ∧
      (x+h)^2+(y+1/2)^2 ≤ r^2 ∧
      (∀ p, p ∈ w.body ↔ shell (X θ p - x) (ε*Y θ p - y)) ∧
      ∀ a, ∃ t : ℝ, -π ≤ t ∧ t ≤ π ∧
        (∀ s : ℝ, cos (a-θ-ε*s) = cos (t-s)) ∧
        (∀ s : ℝ, sin (a-θ-ε*s) = ε*sin (t-s)) ∧
        low w a ≤ x*cos t + y*sin t - h ∧
        low w a ≤ x*cos t + y*sin t - (h*cos t + |sin t|/2) ∧
        low w a ≤ x*cos t + y*sin t - |sin t| := by
  obtain ⟨θ,hb,hc⟩ := w.aligned
  obtain ⟨ε,hε,hy⟩ : ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ Y θ w.c = ε*|Y θ w.c| := by
    rcases le_total 0 (Y θ w.c) with he|he
    · exact ⟨1,Or.inl rfl,by rw [one_mul,abs_of_nonneg he]⟩
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul,abs_of_nonpos he,neg_neg]⟩
  refine ⟨X θ w.c,|Y θ w.c|,θ,ε,hε,abs_nonneg _,hc,?_,?_,?_⟩
  · have hs : shell h (ε/2) :=
      shell_corner (by rw [abs_of_pos h_pos]) (by rcases hε with rfl|rfl <;> norm_num)
    have hp : w.c + world θ h (ε/2) ∈ w.body := by
      rw [← hb]
      exact mem_world (Tile.mk w.c θ) hs
    have hu := hf _ hp
    have he : Y θ w.c + ε/2 = ε*(|Y θ w.c|+1/2) := by linarith only [hy]
    rw [← XY_sq θ, X_add, Y_add, X_world, Y_world, he, mul_pow,
      show ε^2=1 by rcases hε with rfl|rfl <;> norm_num, one_mul] at hu
    exact hu
  · intro p
    rw [← hb]
    change shell (X θ (p-w.c)) (Y θ (p-w.c)) ↔ _
    have ne : ε*Y θ w.c = |Y θ w.c| := by
      rcases hε with rfl|rfl <;> linarith only [hy]
    rw [X_sub, Y_sub, ← ne, ← mul_sub, shell_reflect hε]
  · intro a
    obtain ⟨t,hl,hu,hco,hsi,hangle,hsine⟩ := signed_angle (a-θ) hε
    have hm : X a w.c = X θ w.c*cos t + |Y θ w.c| * sin t := by
      rw [X_turn θ a, hco, hsi]
      linear_combination sin (a-θ) * hy
    have hs := low_support hb a
    have hab : |sin t| = |sin (a-θ)| := by
      rw [hsi,abs_mul,show |ε| = 1 by rcases hε with rfl|rfl <;> norm_num,one_mul]
    refine ⟨t,hl,hu,hangle,hsine,?_⟩
    rw [← hm,hco,hab]
    exact hs

end
end Hex4
