import HWorld

/-! Recover the physical hexagons in the two equality cases. The second
case is unchanged by reflecting the chosen canonical coordinates. -/

namespace Hex4
open Real Set
noncomputable section

def Model (φ : ℝ) (i : Bool) : Set (ℝ × ℝ) :=
  if i then {p | shell (X φ p-D) (Y φ p)}
  else {p | shell (X (φ-π/6) p-h*(R-1)) (Y (φ-π/6) p - (R-1)/2)}

theorem Model_congr {φ ψ : ℝ} (hc : cos φ = cos ψ) (hs : sin φ = sin ψ)
    (i : Bool) : Model φ i = Model ψ i := by
  simp only [Model,X,Y,cos_sub,sin_sub,hc,hs]

private lemma reflected (x y : ℝ) : shell x (-y) ↔ shell x y := by
  rw [shell,shell,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  exact and_congr_right (fun _ => and_comm)

private lemma reflected_turn (x y : ℝ) :
    shell (x/2+h*y) (h*x-y/2) ↔ shell x y := by
  unfold shell
  rw [show (x/2+h*y)/2 + h*(h*x-y/2) = x by linear_combination x*h_sq,
      show (x/2+h*y)/2 - h*(h*x-y/2) = -(x/2-h*y) by linear_combination -x*h_sq,
      abs_neg]
  exact ⟨fun e => ⟨e.2.1,e.1,e.2.2⟩,fun e => ⟨e.2.1,e.1,e.2.2⟩⟩

private lemma reflected_model (θ : ℝ) (p : ℝ × ℝ) :
    shell (X (θ-π/3) p-h*(R-1)) (Y (θ-π/3) p - (R-1)/2) ↔
      shell (X θ p-h*(R-1)) (-Y θ p-(R-1)/2) := by
  have hx : X (θ-π/3) p = X θ p/2 - h*Y θ p := by
    unfold X Y h
    rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]
    ring
  have hy : Y (θ-π/3) p = h*X θ p + Y θ p/2 := by
    unfold X Y h
    rw [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three]
    ring
  have h₁ : X (θ-π/3) p-h*(R-1) =
      (X θ p-h*(R-1))/2 + h*(-Y θ p-(R-1)/2) := by rw [hx]; ring
  have h₂ : Y (θ-π/3) p-(R-1)/2 =
      h*(X θ p-h*(R-1)) - (-Y θ p-(R-1)/2)/2 := by
    rw [hy]
    linear_combination (R-1)*h_sq
  rw [h₁,h₂,reflected_turn]

theorem model_eq {w : Tile} {θ ε x y : ℝ} (he : ε=1 ∨ ε= -1)
    (hb : ∀ p, p ∈ w.body ↔ shell (X θ p - x) (ε*Y θ p - y))
    (hc : (x=D ∧ y=0) ∨ (x=h*(R-1) ∧ y=(R-1)/2)) :
    w.body = Model (θ+ε*shift x y) (decide (y=0)) := by
  ext p
  rw [hb]
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hz : shift D 0 = 0 := by simp [shift]
    rw [hz,mul_zero,add_zero,sub_zero,decide_eq_true (rfl : (0:ℝ) = 0)]
    change shell (X θ p-D) (ε*Y θ p) ↔ shell (X θ p-D) (Y θ p)
    rcases he with rfl|rfl
    · rw [one_mul]
    · rw [neg_one_mul,reflected]
  · have hs : shift (h*(R-1)) ((R-1)/2) = π/6 := by
      apply mul_left_cancel₀ K_pos.ne'
      rw [shift_mul]
      have e := K_pi
      unfold q at e
      linarith only [e,contact]
    have hn : (R-1)/2 ≠ 0 := by linarith [R_bounds.1]
    rw [hs,decide_eq_false hn]
    change _ ↔ shell (X (θ+ε*(π/6)-π/6) p-h*(R-1)) (Y (θ+ε*(π/6)-π/6) p-(R-1)/2)
    rcases he with rfl|rfl
    · rw [one_mul, one_mul, add_sub_cancel_right]
    · rw [neg_one_mul,show θ+ -1*(π/6)-π/6 = θ-π/3 by ring, reflected_model]

end
end Hex4
