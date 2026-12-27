import FiveBase

/-! A regular hexagon given by the three pairs of parallel supporting
lines. Its vertices in body coordinates are (0, ±1) and (±h, ±1/2). -/

namespace Hex5
open Real Set
noncomputable section

structure Tile where
  c : ℝ × ℝ
  θ : ℝ

def X (a : ℝ) (p : ℝ × ℝ) : ℝ := p.1*cos a + p.2*sin a

def Y (a : ℝ) (p : ℝ × ℝ) : ℝ := -p.1*sin a + p.2*cos a

def world (a x y : ℝ) : ℝ × ℝ :=
  (x*cos a-y*sin a, x*sin a+y*cos a)

def shell (x y : ℝ) : Prop :=
  |x| ≤ h ∧ |x/2 + h*y| ≤ h ∧ |x/2 - h*y| ≤ h

def Tile.body (w : Tile) : Set (ℝ × ℝ) :=
  {p | shell (X w.θ (p - w.c)) (Y w.θ (p - w.c))}

def Fits (w : Tile) (r : ℝ) : Prop :=
  ∀ p ∈ w.body, p.1^2 + p.2^2 ≤ r^2

def low (w : Tile) (a : ℝ) : ℝ := sInf (X a '' w.body)

lemma X_add (a : ℝ) (p q : ℝ × ℝ) : X a (p+q) = X a p + X a q := by
  simp only [X,Prod.fst_add,Prod.snd_add]
  ring

lemma Y_add (a : ℝ) (p q : ℝ × ℝ) : Y a (p+q) = Y a p + Y a q := by
  simp only [Y,Prod.fst_add,Prod.snd_add]
  ring

lemma X_sub (a : ℝ) (p q : ℝ × ℝ) : X a (p-q) = X a p - X a q := by
  simp only [X,Prod.fst_sub,Prod.snd_sub]
  ring

lemma Y_sub (a : ℝ) (p q : ℝ × ℝ) : Y a (p-q) = Y a p - Y a q := by
  simp only [Y,Prod.fst_sub,Prod.snd_sub]
  ring

lemma X_world (a x y : ℝ) : X a (world a x y) = x := by
  unfold X world
  dsimp only
  linear_combination x * Real.sin_sq_add_cos_sq a

lemma Y_world (a x y : ℝ) : Y a (world a x y) = y := by
  unfold Y world
  dsimp only
  linear_combination y * Real.sin_sq_add_cos_sq a

lemma XY_sq (a : ℝ) (p : ℝ × ℝ) : X a p ^ 2 + Y a p ^ 2 = p.1^2 + p.2^2 := by
  unfold X Y
  linear_combination (p.1^2+p.2^2)*Real.sin_sq_add_cos_sq a

lemma X_turn (a b : ℝ) (p : ℝ × ℝ) :
    X b p = X a p*cos (b-a) + Y a p*sin (b-a) := by
  unfold X Y
  rw [cos_sub, sin_sub]
  linear_combination -(p.1*cos b + p.2*sin b)*Real.sin_sq_add_cos_sq a

lemma mem_world (w : Tile) {x y : ℝ} (hs : shell x y) :
    w.c + world w.θ x y ∈ w.body := by
  change shell (X w.θ _) (Y w.θ _)
  rw [add_sub_cancel_left, X_world, Y_world]
  exact hs

lemma shell_bounds {x y : ℝ} (hv : shell x y) :
    |x| ≤ h ∧ |y| ≤ 1 ∧ x^2 + y^2 ≤ 1 := by
  obtain ⟨hx, hp, hm⟩ := hv
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  have hs : h*|y| ≤ h - |x|/2 := by
    rcases le_total 0 x with h₁|h₁ <;> rcases le_total 0 y with h₂|h₂ <;>
      simp only [abs_of_nonneg,abs_of_nonpos,h₁,h₂] <;> linarith
  have hy : |y| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ h_pos).mp
    linarith [abs_nonneg x]
  refine ⟨hx,hy,?_⟩
  have hh := pow_le_pow_left₀ (mul_nonneg h_pos.le (abs_nonneg y)) hs 2
  rw [mul_pow, sq_abs, h_sq, sub_sq, div_pow, sq_abs, h_sq] at hh
  have hh' := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  rw [← pow_two, sq_abs] at hh'
  linarith

lemma low_le (w : Tile) (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ w.body) :
    low w a ≤ X a p := by
  apply csInf_le _ (show X a p ∈ X a '' w.body from ⟨p,hp,rfl⟩)
  refine ⟨X a w.c - 1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hs := (shell_bounds hz).2.2
  rw [XY_sq, ← XY_sq a, X_sub] at hs
  nlinarith [sq_nonneg (Y a (z-w.c))]

end
end Hex5
