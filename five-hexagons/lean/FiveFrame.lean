import FiveWorld

/-! Choose the outward-facing one of the six facet normals by maximizing
its scalar product with the center. -/

namespace Hex5
open Real Set
noncomputable section

private lemma X_next (a : ℝ) (p : ℝ × ℝ) :
    X (a+π/3) p = X a p/2 + h*Y a p := by
  unfold X Y h
  rw [cos_add, sin_add, cos_pi_div_three, sin_pi_div_three]
  ring

private lemma X_prev (a : ℝ) (p : ℝ × ℝ) :
    X (a-π/3) p = X a p/2 - h*Y a p := by
  unfold X Y h
  rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]
  ring

private lemma Y_next (a : ℝ) (p : ℝ × ℝ) :
    Y (a+π/3) p = Y a p/2 - h*X a p := by
  unfold X Y h
  rw [cos_add, sin_add, cos_pi_div_three, sin_pi_div_three]
  ring

private lemma shell_turn (x y : ℝ) :
    shell (x/2+h*y) (y/2-h*x) ↔ shell x y := by
  unfold shell
  rw [show (x/2+h*y)/2 + h*(y/2-h*x) = -(x/2-h*y) by linear_combination -x*h_sq,
      show (x/2+h*y)/2 - h*(y/2-h*x) = x by linear_combination x*h_sq, abs_neg]
  exact ⟨fun u => ⟨u.2.2,u.1,u.2.1⟩,fun u => ⟨u.2.1,u.2.2,u.1⟩⟩

lemma Tile.body_next (c : ℝ × ℝ) (a : ℝ) :
    (Tile.mk c (a+π/3)).body = (Tile.mk c a).body := by
  ext p
  change shell (X (a+π/3) (p-c)) (Y (a+π/3) (p-c)) ↔ shell (X a (p-c)) (Y a (p-c))
  rw [X_next,Y_next,shell_turn]

lemma Tile.aligned (w : Tile) :
    ∃ θ : ℝ, (Tile.mk w.c θ).body = w.body ∧ 2*h*|Y θ w.c| ≤ X θ w.c := by
  let a (i : ℕ) := w.θ + (i:ℝ)*(π/3)
  have a_step (i : ℕ) : a (i+1) = a i + π/3 := by
    simp only [a,Nat.cast_add,Nat.cast_one]
    ring
  have a_zero : a 0 = w.θ := by simp [a]
  have a_five : a 5 = a 0 - π/3 + 2*π := by
    norm_num [a]
    ring
  have periodic (z : ℝ) : X (z + 2*π) w.c = X z w.c := by
    rw [X, X, cos_add_two_pi, sin_add_two_pi]
  have bodies (i : ℕ) : (Tile.mk w.c (a i)).body = w.body := by
    induction i with
    | zero => rw [a_zero]
    | succ i ih => rw [a_step,Tile.body_next,ih]
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range 6)
    (fun j => X (a j) w.c) (by simp)
  have hi' := Finset.mem_range.mp hi
  have hf : X (a i + π/3) w.c ≤ X (a i) w.c := by
    by_cases he : i = 5
    · rw [he, show a 5 + π/3 = a 0 + 2*π by rw [a_five]; ring, periodic]
      exact hmax 0 (by simp) |>.trans_eq (by rw [he])
    · rw [← a_step]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hb : X (a i - π/3) w.c ≤ X (a i) w.c := by
    by_cases he : i = 0
    · have e := hmax 5 (by simp)
      rw [a_five,periodic] at e
      rwa [he] at e ⊢
    · rw [show a i - π/3 = a (i-1) by
        have e := a_step (i-1)
        rw [Nat.sub_add_cancel (by omega)] at e
        exact sub_eq_of_eq_add e]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  rw [X_next] at hf
  rw [X_prev] at hb
  refine ⟨a i,bodies i,?_⟩
  rcases le_total 0 (Y (a i) w.c) with e|e
  · rw [abs_of_nonneg e]
    linarith
  · rw [abs_of_nonpos e]
    linarith

end
end Hex5
