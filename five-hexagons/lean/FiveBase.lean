import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Constants for five regular hexagons of side one. -/
namespace Hex5
noncomputable section
open Real

def h : ℝ := Real.sqrt 3 / 2
def A : ℝ := 1/(2*sin (π/5))
def D : ℝ := h + A*cos (π/5)
def R : ℝ := Real.sqrt ((D+h)^2+1/4)
def q : ℝ := h-D/2
def C : ℝ := h*(D-h)+1/4
def L : ℝ := π/3
def P : ℝ := 4*π/15
def E : ℝ := π/15
def m : ℝ := 53/50

lemma h_sq : h^2 = 3/4 := by
  rw [h, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma h_bounds : 866/1000 < h ∧ h < 8661/10000 := by
  have hp : 0 < h := by unfold h; positivity
  constructor <;> nlinarith [h_sq]

lemma h_pos : 0 < h := by linarith [h_bounds.1]

lemma D_sq : (D+h)^2 + (1/2:ℝ)^2 = R^2 := by
  rw [R, Real.sq_sqrt (by positivity)]
  ring

end
end Hex5
