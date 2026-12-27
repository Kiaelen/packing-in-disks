/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

`Square`, `Circle` and `Packing` are copied word for word from Formal Conjectures
(google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/SquarePacking.lean,
commit d4399c9755950c03b62b547218037120d8d73865). The other shapes were added by
Packing Arena on the same model.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- The regular polygon with `k` sides of length `side`, without its border: the points
that are, in the direction of each side, closer to the centre than that side. -/
def RegularPolygon (k : ℕ) (side : ℝ) : Set ℝ² :=
  {p : ℝ² | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

end SquarePacking

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

-- FiveBase.lean
section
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
end

-- FiveNum.lean
section
/-! Exact algebra and rational enclosures for the pentagonal construction. -/
namespace Hex5
open Real
noncomputable section

lemma fifth_cos : cos (2*π/5) = (√5-1)/4 := by
  rw [show 2*π/5=2*(π/5) by ring, cos_two_mul, cos_pi_div_five]
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma fifth_second_cos : cos (4*π/5) = -(1+√5)/4 := by
  rw [show 4*π/5=π-π/5 by ring, cos_pi_sub, cos_pi_div_five]
  ring

lemma fifth_sin_pos : 0 < sin (π/5) :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

lemma fifth_cos_pos : 0 < cos (π/5) := by
  rw [cos_pi_div_five]; positivity

lemma h_precise : 866025/1000000 < h ∧ h < 866026/1000000 := by
  constructor <;> nlinarith [h_pos,h_sq]

lemma sqrt5_precise : 22360679/10000000 < √5 ∧ √5 < 22360680/10000000 := by
  constructor <;> nlinarith [sqrt_nonneg (5:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma cos36_precise : 8090169/10000000 < cos (π/5) ∧ cos (π/5) < 8090171/10000000 := by
  rw [cos_pi_div_five]
  constructor <;> linarith [sqrt5_precise.1,sqrt5_precise.2]

lemma sin36_precise : 587785/1000000 < sin (π/5) ∧ sin (π/5) < 587786/1000000 := by
  have hc : cos (π/5)^2 = (3+√5)/8 := by
    rw [cos_pi_div_five]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  constructor <;> nlinarith [fifth_sin_pos, sin_sq_add_cos_sq (π/5),
    sqrt5_precise.1,sqrt5_precise.2]

lemma cos72_precise : 3090169/10000000 < cos (2*π/5) ∧ cos (2*π/5) < 3090171/10000000 := by
  rw [fifth_cos]
  constructor <;> linarith [sqrt5_precise.1,sqrt5_precise.2]

lemma sin72_precise : 951056/1000000 < sin (2*π/5) ∧ sin (2*π/5) < 951057/1000000 := by
  have hc : cos (2*π/5)^2 = (3-√5)/8 := by
    rw [fifth_cos]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hs : 0 < sin (2*π/5) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  constructor <;> nlinarith [sin_sq_add_cos_sq (2*π/5),sqrt5_precise.1,sqrt5_precise.2]

lemma D_shift : D-h=cos (π/5)/(2*sin (π/5)) := by
  unfold D A
  ring

lemma shift_precise : 68818/100000 < D-h ∧ D-h < 68820/100000 := by
  have hs := mul_pos (by norm_num : (0:ℝ) < 2) fifth_sin_pos
  rw [D_shift, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor <;> linarith [cos36_precise.1,cos36_precise.2,sin36_precise.1,sin36_precise.2]

lemma D_bounds : 15542/10000 < D ∧ D < 15543/10000 := by
  constructor <;> linarith [shift_precise.1,shift_precise.2,h_precise.1,h_precise.2]

lemma R_bounds : 2471/1000 < R ∧ R < 2472/1000 := by
  have hr : 0 ≤ R := by unfold R; positivity
  have hlo : 24202/10000 < D+h := by linarith [D_bounds.1,h_precise.1]
  have hhi : D+h < 24204/10000 := by linarith [D_bounds.2,h_precise.2]
  have hsum : 0 < D+h := by linarith
  constructor <;> nlinarith [D_sq,pow_lt_pow_left₀ hlo (by norm_num) (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hhi hsum.le (by decide : 2 ≠ 0)]

lemma q_bounds : 889/10000 < q ∧ q < 89/1000 := by
  unfold q
  constructor <;> linarith [shift_precise.1,shift_precise.2,h_precise.1,h_precise.2]

lemma C_bounds : 8459/10000 < C ∧ C < 8461/10000 := by
  unfold C
  have lo := mul_lt_mul_of_pos_right h_precise.1 (show 0 < D-h by linarith [shift_precise.1])
  have hi := mul_lt_mul_of_pos_right h_precise.2 (show 0 < D-h by linarith [shift_precise.1])
  constructor <;> linarith [shift_precise.1,shift_precise.2]

private lemma side_prod :
    82363/100000 < h*sin (2*π/5) ∧ h*sin (2*π/5) < 82365/100000 := by
  have ps : 0 < sin (2*π/5) := by linarith [sin72_precise.1]
  constructor <;> linarith [mul_lt_mul_of_pos_right h_precise.1 ps,
    mul_lt_mul_of_pos_right h_precise.2 ps,sin72_precise.1,sin72_precise.2]

private lemma edge_prod :
    26761/100000 < h*cos (2*π/5) ∧ h*cos (2*π/5) < 26762/100000 := by
  have pc : 0 < cos (2*π/5) := by linarith [cos72_precise.1]
  constructor <;> linarith [mul_lt_mul_of_pos_right h_precise.1 pc,
    mul_lt_mul_of_pos_right h_precise.2 pc,cos72_precise.1,cos72_precise.2]

lemma cosP_bounds : 6691/10000 < cos P ∧ cos P < 6692/10000 := by
  rw [show P=π-π/3-2*π/5 by unfold P; ring, cos_sub, cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [side_prod.1,side_prod.2,cos72_precise.1,cos72_precise.2]

lemma sinP_bounds : 7431/10000 < sin P ∧ sin P < 7432/10000 := by
  rw [show P=π-π/3-2*π/5 by unfold P; ring, sin_sub, cos_pi_sub,sin_pi_sub,
    cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [edge_prod.1,edge_prod.2,sin72_precise.1,sin72_precise.2]

lemma cosE_bounds : 9781/10000 < cos E ∧ cos E < 9782/10000 := by
  rw [show E=2*π/5-π/3 by unfold E; ring, cos_sub,cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [side_prod.1,side_prod.2,cos72_precise.1,cos72_precise.2]

lemma sinE_bounds : 2079/10000 < sin E ∧ sin E < 208/1000 := by
  rw [show E=2*π/5-π/3 by unfold E; ring, sin_sub,cos_pi_div_three,sin_pi_div_three,← h]
  constructor <;> linarith [edge_prod.1,edge_prod.2,sin72_precise.1,sin72_precise.2]

end
end Hex5
end

-- FiveWorld.lean
section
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
end

-- FiveUpper.lean
section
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
end

-- FivePoly.lean
section
/-! Rational lower bounds on the endpoint slacks.
The rational parameter r is tan(f/2). We multiply each bound by 1+r². -/
namespace Hex5
noncomputable section

def gapPoly (y : ℝ) : ℝ :=
  y*(2065/10000+y*(215/1000+y*(18/1000+y*(1/100))))
def ca (r : ℝ) : ℝ := 1-r^2
def sa (r : ℝ) : ℝ := 2*r
def den (r : ℝ) : ℝ := 1+r^2

def slackZero (y r : ℝ) : ℝ :=
  847/1000*ca r-6434/10000*sa r-(6883/10000-gapPoly y)*den r

def slackNegL (y r : ℝ) : ℝ :=
  (gapPoly y/2+866/1000*y)*den r+889/10000*2*r^2-53/50*sa r

def slackMinusL (y r : ℝ) : ℝ :=
  -89/1000*2*r^2-8461/10000*sa r + gapPoly y*(ca r/2+866/1000*sa r)
    +y*(866/1000*ca r-sa r/2)

def slackMinusP (y r : ℝ) : ℝ :=
  889/10000*2*r^2-8461/10000*sa r + gapPoly y*(6691/10000*ca r+7431/10000*sa r)
    +y*(7431/10000*ca r-6692/10000*sa r)

def slackPlusP (y r : ℝ) : ℝ :=
  889/10000*2*r^2+8459/10000*sa r + gapPoly y*(6691/10000*ca r-7432/10000*sa r)
    -y*(7432/10000*ca r+6692/10000*sa r)

def slackPlusP' (y r : ℝ) : ℝ :=
  slackPlusP y r+9781/10000*sa r-208/1000*ca r

def slackPlusL (y r : ℝ) : ℝ :=
  -89/1000*2*r^2+1845/1000*sa r-y*(8661/10000*ca r+sa r/2)

def slackPosL (y r : ℝ) : ℝ :=
  889/10000*2*r^2+8459/10000*sa r+(gapPoly y/2-8661/10000*y)*den r

def slackPosL' (y r : ℝ) : ℝ :=
  -1336/10000*ca r+10551/10000*sa r+889/10000*den r+
    (gapPoly y/2-8661/10000*y)*den r

def ratio (y : ℝ) : ℝ :=
  if y ≤ 1/4 then 227/500*y else 4/125+8/25*y

end
end Hex5
end

-- FiveArc.lean
section
/-! The extreme possible center on each radial ray. -/
namespace Hex5
noncomputable section
open Real

structure Arc (x y : ℝ) : Prop where
  hy : 0 ≤ y
  cone : 2*h*y ≤ x
  eq : (x+h)^2 + (y+1/2)^2 = R^2

namespace Arc
variable {x y : ℝ} (a : Arc x y)
include a

lemma nonneg : 0 ≤ x :=
  (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) a.hy).trans a.cone

lemma y_max : y ≤ (R-1)/2 := by
  have hf : 2*h*(y+1/2) ≤ x+h := by linarith [a.cone]
  have hs := pow_le_pow_left₀ (by have := h_pos; have := a.hy; positivity) hf 2
  rw [mul_pow,mul_pow,h_sq] at hs
  nlinarith only [hs,a.eq,R_bounds.1]

lemma y_bound : y ≤ 736/1000 := by linarith [a.y_max,R_bounds.2]

lemma lower : 127/100 ≤ x := by
  have hf : (y+1/2)^2 ≤ (R/2)^2 := by
    exact pow_le_pow_left₀ (by linarith [a.hy]) (by linarith [a.y_max]) _
  have hs : (h*R)^2 ≤ (x+h)^2 := by
    rw [mul_pow,h_sq]
    linarith only [hf,a.eq]
  have hh : h*R ≤ x+h := by nlinarith only [hs,a.nonneg,h_pos]
  nlinarith only [hh,h_bounds.1,h_bounds.2,R_bounds.1]

lemma upper : x ≤ D := by
  nlinarith only [D_sq,a.eq,a.hy,D_bounds.1,h_pos,sq_nonneg y]

lemma gap : (D-x)*(D+x+2*h) = y+y^2 := by linarith only [a.eq,D_sq]

lemma gap_bound : gapPoly y ≤ D-x := by
  have hy := a.hy
  have hz := sub_nonneg.mpr a.upper
  have hh : 2*(D+h) ≤ 4842/1000 := by linarith [D_bounds.2,h_bounds.2]
  have ha : y+y^2+(D-x)^2 ≤ 4842/1000*(D-x) := by
    linarith only [a.gap,mul_le_mul_of_nonneg_right hh hz]
  have e₁ : 2065/10000*y ≤ D-x := by
    linarith only [ha,hy,sq_nonneg y,sq_nonneg (D-x)]
  have e₂ : 2065/10000*y+215/1000*y^2 ≤ D-x := by
    have h₁ := pow_le_pow_left₀ (by positivity) e₁ 2
    linarith only [ha,hy,h₁,sq_nonneg y]
  have e₃ : 2065/10000*y+215/1000*y^2+18/1000*y^3 ≤ D-x := by
    have h₂ := pow_le_pow_left₀ (by positivity) e₂ 2
    linarith only [ha,hy,h₂,sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4]
  have h₃ := pow_le_pow_left₀ (by positivity) e₃ 2
  unfold gapPoly
  linarith only [ha,hy,h₃,sq_nonneg y,pow_nonneg hy 3,pow_nonneg hy 4,
    pow_nonneg hy 5,pow_nonneg hy 6]

lemma x_at_zero (e : y = 0) : x = D := by
  have hs := a.gap
  rw [e] at hs
  have hp : 0 < D+x+2*h := by linarith [a.nonneg,h_pos,D_bounds.1]
  have he : D-x = 0 := (mul_eq_zero.mp (show (D-x)*(D+x+2*h) = 0 by linarith)).resolve_right hp.ne'
  linarith
end Arc

lemma radial_extension {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) :
    ∃ u v : ℝ, Arc u v ∧ ∀ t, 0 < x*cos t+y*sin t →
      x*cos t+y*sin t ≤ u*cos t+v*sin t ∧
      (x*cos t+y*sin t = u*cos t+v*sin t → x = u ∧ y = v) := by
  have hx : 0 ≤ x := (mul_nonneg (by linarith [h_pos] : 0 ≤ 2*h) hy).trans hc
  rcases hx.eq_or_lt with he|hp
  · have ey : y = 0 := by nlinarith only [hc,hy,he,h_pos]
    refine ⟨D,0,⟨le_rfl,by linarith [D_bounds.1],by simpa using D_sq⟩,?_⟩
    intro t ht
    rw [← he,ey] at ht
    linarith
  let F : ℝ → ℝ := fun z => (z*x+h)^2+(z*y+1/2)^2
  let k := 1+R/x
  have hR : 0 < R := by linarith [R_bounds.1]
  have hk : 1 ≤ k := by unfold k; exact le_add_of_nonneg_right (by positivity)
  have he : k*x = x+R := by unfold k; rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  have hf : R^2 ∈ Set.Icc (F 1) (F k) := by
    constructor
    · simpa [F] using hr
    · unfold F
      rw [he]
      exact le_add_of_le_of_nonneg
        (pow_le_pow_left₀ hR.le (by linarith [h_pos]) 2) (sq_nonneg _)
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hk
    (show ContinuousOn F _ by unfold F; fun_prop) hf
  have hz₀ : 0 ≤ z := by linarith [hz.1]
  refine ⟨z*x,z*y,⟨mul_nonneg hz₀ hy,?_,hz'⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hc hz₀]
  intro t ht
  have hm := mul_le_mul_of_nonneg_right hz.1 ht.le
  refine ⟨by linarith only [hm],fun h' => ?_⟩
  have hs : z = 1 := by
    apply mul_right_cancel₀ ht.ne'
    linarith only [h']
  simp [hs]

lemma center_bound {x y : ℝ} (hy : 0 ≤ y) (hc : 2*h*y ≤ x)
    (hr : (x+h)^2+(y+1/2)^2 ≤ R^2) (t : ℝ) :
    x*cos t+y*sin t ≤ D := by
  have hx : 0 ≤ x := (by have := h_pos; positivity : 0 ≤ 2*h*y).trans hc
  have hm := mul_le_mul_of_nonneg_left hc (mul_nonneg h_pos.le hy)
  have hz : 3*(x^2+y^2) ≤ (2*h*x+y)^2 := by
    have e : 4*h^2*x^2 = 3*x^2 := by rw [h_sq]; ring
    have e' : h*y*(2*h*y) = 3*y^2/2 := by linear_combination 2*y^2 * h_sq
    linarith [sq_nonneg y]
  have hd : x^2+y^2 ≤ D^2 := by
    by_contra! h'
    have hs : (2*h*D)^2 < (2*h*x+y)^2 := by
      rw [mul_pow,mul_pow,h_sq]
      linarith
    have hm' : 2*h*D < 2*h*x+y := by
      have : 0 ≤ 2*h*x+y := by have := h_pos; positivity
      nlinarith
    linarith [D_sq]
  have e : (x*cos t+y*sin t)^2 + (x*sin t-y*cos t)^2 = x^2 + y^2 := by
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq t
  nlinarith only [e,hd,D_bounds.1,sq_nonneg (x*sin t-y*cos t)]

end
end Hex5
end

-- FiveCert.lean
section
/-! Bernstein certificates on the two parameter ranges. Each identity is
    verified in the ordered field of reals and each coefficient is nonnegative. -/
namespace Hex5
noncomputable section
set_option maxHeartbeats 1200000

lemma slackZero_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackZero y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackZero y (227/500*y)-y/10000 =
      406272/625*y^0*(1/4-y)^6 +
      274479424/78125*y^1*(1/4-y)^5 +
      76076015263/9765625*y^2*(1/4-y)^4 +
      352810531593/39062500*y^3*(1/4-y)^3 +
      448316590609/78125000*y^4*(1/4-y)^2 +
      293021038957/156250000*y^5*(1/4-y)^1 +
      151219639837/625000000*y^6*(1/4-y)^0 := by
    unfold slackZero gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackNegL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackNegL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackNegL y (227/500*y)-y/10000 =
      21344/3125*y^1*(1/4-y)^5 +
      693868562/9765625*y^2*(1/4-y)^4 +
      17911683649/78125000*y^3*(1/4-y)^3 +
      51598613617/156250000*y^4*(1/4-y)^2 +
      69599745421/312500000*y^5*(1/4-y)^1 +
      71920723421/1250000000*y^6*(1/4-y)^0 := by
    unfold slackNegL gapPoly sa den
    ring
  rw [e]
  positivity

lemma slackMinusL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackMinusL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusL y (227/500*y)-y/10000 =
      16071296/78125*y^1*(1/4-y)^5 +
      1898506042/1953125*y^2*(1/4-y)^4 +
      28587883931/15625000*y^3*(1/4-y)^3 +
      53554405771/31250000*y^4*(1/4-y)^2 +
      49888107347/62500000*y^5*(1/4-y)^1 +
      7388488459/50000000*y^6*(1/4-y)^0 := by
    unfold slackMinusL gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackMinusP_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackMinusP y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusP y (227/500*y)-y/10000 =
      9032828/78125*y^1*(1/4-y)^5 +
      1970410061/3906250*y^2*(1/4-y)^4 +
      67181865429393/78125000000*y^3*(1/4-y)^3 +
      110822300686473/156250000000*y^4*(1/4-y)^2 +
      3479472330933/12500000000*y^5*(1/4-y)^1 +
      50270979049109/1250000000000*y^6*(1/4-y)^0 := by
    unfold slackMinusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusP_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPlusP y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusP y (227/500*y)-y/10000 =
      13035708/78125*y^1*(1/4-y)^5 +
      6731114596/9765625*y^2*(1/4-y)^4 +
      84996901245393/78125000000*y^3*(1/4-y)^3 +
      124420798788473/156250000000*y^4*(1/4-y)^2 +
      3143094006093/12500000000*y^5*(1/4-y)^1 +
      25880366037109/1250000000000*y^6*(1/4-y)^0 := by
    unfold slackPlusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusP'_00 {y : ℝ} (ha : 9/40 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPlusP' y (227/500*y) := by
  have ea : 0 ≤ y-9/40 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusP' y (227/500*y)-y/10000 =
      1833583332464952509/250000000000*(y-9/40)^0*(1/4-y)^6 +
      7950043850558176337/62500000000*(y-9/40)^1*(1/4-y)^5 +
      1311508839411152007/2500000000*(y-9/40)^2*(1/4-y)^4 +
      304090912075997183/312500000*(y-9/40)^3*(1/4-y)^3 +
      116705435377773719/125000000*(y-9/40)^4*(1/4-y)^2 +
      2840192779146593/6250000*(y-9/40)^5*(1/4-y)^1 +
      111426390997109/1250000*(y-9/40)^6*(1/4-y)^0 := by
    unfold slackPlusP' slackPlusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPlusL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusL y (227/500*y)-y/10000 =
      40453/3125*y^1*(1/4-y)^2 +
      747723919/31250000*y^2*(1/4-y)^1 +
      27901806189/2500000000*y^3*(1/4-y)^0 := by
    unfold slackPlusL ca sa
    ring
  rw [e]
  positivity

lemma slackPosL_00 {y : ℝ} (ha : 0 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPosL y (227/500*y) := by
  have ea : 0 ≤ y-0 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL y (227/500*y)-y/10000 =
      410176/78125*y^1*(1/4-y)^5 +
      616728562/9765625*y^2*(1/4-y)^4 +
      14892376031/78125000*y^3*(1/4-y)^3 +
      38419727909/156250000*y^4*(1/4-y)^2 +
      9142090801/62500000*y^5*(1/4-y)^1 +
      41384857533/1250000000*y^6*(1/4-y)^0 := by
    unfold slackPosL gapPoly sa den
    ring
  rw [e]
  positivity

lemma slackPosL'_00 {y : ℝ} (ha : 9/40 ≤ y) (hb : y ≤ 1/4) :
    y/10000 ≤ slackPosL' y (227/500*y) := by
  have ea : 0 ≤ y-9/40 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/4-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL' y (227/500*y)-y/10000 =
      1093505030791521/50000000*(y-9/40)^0*(1/4-y)^6 +
      1951098613048133/12500000*(y-9/40)^1*(1/4-y)^5 +
      1131365371397183/2500000*(y-9/40)^2*(1/4-y)^4 +
      214593708886047/312500*(y-9/40)^3*(1/4-y)^3 +
      72206267899631/125000*(y-9/40)^4*(1/4-y)^2 +
      1601040212057/6250*(y-9/40)^5*(1/4-y)^1 +
      58609748797/1250*(y-9/40)^6*(1/4-y)^0 := by
    unfold slackPosL' gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackZero_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackZero y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackZero y (4/125+8/25*y)-y/10000 =
      960899551562500/205891132094649*(y-1/4)^0*(92/125-y)^6 +
      1427570839625000/68630377364883*(y-1/4)^1*(92/125-y)^5 +
      2465525403669500/68630377364883*(y-1/4)^2*(92/125-y)^4 +
      6116287128010448/205891132094649*(y-1/4)^3*(92/125-y)^3 +
      20119524117748256/1715759434122075*(y-1/4)^4*(92/125-y)^2 +
      17478429352098304/8578797170610375*(y-1/4)^5*(92/125-y)^1 +
      732408236785648384/3217048938978890625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackZero gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackNegL_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackNegL y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackNegL y (4/125+8/25*y)-y/10000 =
      266915413281250/205891132094649*(y-1/4)^0*(92/125-y)^6 +
      1520928072312500/68630377364883*(y-1/4)^1*(92/125-y)^5 +
      6558883754114750/68630377364883*(y-1/4)^2*(92/125-y)^4 +
      38645684130678824/205891132094649*(y-1/4)^3*(92/125-y)^3 +
      329307576821214128/1715759434122075*(y-1/4)^4*(92/125-y)^2 +
      857987569167749152/8578797170610375*(y-1/4)^5*(92/125-y)^1 +
      67809367652042824192/3217048938978890625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackNegL gapPoly sa den
    ring
  rw [e]
  positivity

lemma slackMinusL_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackMinusL y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusL y (4/125+8/25*y)-y/10000 =
      608820886718750/205891132094649*(y-1/4)^0*(92/125-y)^6 +
      2093054341000000/68630377364883*(y-1/4)^1*(92/125-y)^5 +
      7296614516959750/68630377364883*(y-1/4)^2*(92/125-y)^4 +
      37006389932978344/205891132094649*(y-1/4)^3*(92/125-y)^3 +
      277897562601085744/1715759434122075*(y-1/4)^4*(92/125-y)^2 +
      3227983014532390432/42893985853051875*(y-1/4)^5*(92/125-y)^1 +
      45834282183529630208/3217048938978890625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackMinusL gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackMinusP_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackMinusP y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackMinusP y (4/125+8/25*y)-y/10000 =
      795655492159375/823564528378596*(y-1/4)^0*(92/125-y)^6 +
      1937889946736425/137260754729766*(y-1/4)^1*(92/125-y)^5 +
      73097079469491481/1372607547297660*(y-1/4)^2*(92/125-y)^4 +
      11757680556483822527/128681957559155625*(y-1/4)^3*(92/125-y)^3 +
      87176628433738173194/1072349646326296875*(y-1/4)^4*(92/125-y)^2 +
      196810255970965321396/5361748231631484375*(y-1/4)^5*(92/125-y)^1 +
      13428790224452017316416/2010655586861806640625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackMinusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusP'_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackPlusP' y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusP' y (4/125+8/25*y)-y/10000 =
      1047506153096875/823564528378596*(y-1/4)^0*(92/125-y)^6 +
      2770337156805175/137260754729766*(y-1/4)^1*(92/125-y)^5 +
      103159728070584481/1372607547297660*(y-1/4)^2*(92/125-y)^4 +
      15926521386033858527/128681957559155625*(y-1/4)^3*(92/125-y)^3 +
      110458925719102017194/1072349646326296875*(y-1/4)^4*(92/125-y)^2 +
      225402636494227818196/5361748231631484375*(y-1/4)^5*(92/125-y)^1 +
      13176861711642246116416/2010655586861806640625*(y-1/4)^6*(92/125-y)^0 := by
    unfold slackPlusP' slackPlusP gapPoly ca sa
    ring
  rw [e]
  positivity

lemma slackPlusL_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackPlusL y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPlusL y (4/125+8/25*y)-y/10000 =
      35252762/23914845*(y-1/4)^0*(92/125-y)^3 +
      4981297972/996451875*(y-1/4)^1*(92/125-y)^2 +
      125881917346/24911296875*(y-1/4)^2*(92/125-y)^1 +
      3021033312736/1868347265625*(y-1/4)^3*(92/125-y)^0 := by
    unfold slackPlusL ca sa
    ring
  rw [e]
  positivity

lemma slackPosL'_10 {y : ℝ} (ha : 1/4 ≤ y) (hb : y ≤ 1/2) :
    y/10000 ≤ slackPosL' y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/4 := sub_nonneg.mpr ha
  have eb : 0 ≤ 1/2-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL' y (4/125+8/25*y)-y/10000 =
      330753506/9765625*(y-1/4)^0*(1/2-y)^6 +
      1604178492/9765625*(y-1/4)^1*(1/2-y)^5 +
      647346066/1953125*(y-1/4)^2*(1/2-y)^4 +
      697802856/1953125*(y-1/4)^3*(1/2-y)^3 +
      425989808/1953125*(y-1/4)^4*(1/2-y)^2 +
      703475136/9765625*(y-1/4)^5*(1/2-y)^1 +
      99240032/9765625*(y-1/4)^6*(1/2-y)^0 := by
    unfold slackPosL' gapPoly ca sa den
    ring
  rw [e]
  positivity

lemma slackPosL'_11 {y : ℝ} (ha : 1/2 ≤ y) (hb : y ≤ 92/125) :
    y/10000 ≤ slackPosL' y (4/125+8/25*y) := by
  have ea : 0 ≤ y-1/2 := sub_nonneg.mpr ha
  have eb : 0 ≤ 92/125-y := sub_nonneg.mpr hb
  rw [← sub_nonneg]
  have e : slackPosL' y (4/125+8/25*y)-y/10000 =
      1211426171875/84361067282*(y-1/2)^0*(92/125-y)^6 +
      3011811553125/42180533641*(y-1/2)^1*(92/125-y)^5 +
      13047304631375/84361067282*(y-1/2)^2*(92/125-y)^4 +
      7992333520491/42180533641*(y-1/2)^3*(92/125-y)^3 +
      147079141496256/1054513341025*(y-1/2)^4*(92/125-y)^2 +
      61490458063221/1054513341025*(y-1/2)^5*(92/125-y)^1 +
      7050842673481628/659070838140625*(y-1/2)^6*(92/125-y)^0 := by
    unfold slackPosL' gapPoly ca sa den
    ring
  rw [e]
  positivity

end
end Hex5
end

-- FiveCertified.lean
section
/-! The rational certificates with the parameter selected for each tile. -/
namespace Hex5
noncomputable section
open Real

structure Certified (y r : ℝ) : Prop where
  hy : 0 ≤ y
  hu : y ≤ 736/1000
  hr : 0 ≤ r
  hv : r ≤ 26752/100000
  low : 1/4 ≤ y → 112/1000 ≤ r
  high : y ≤ 225/1000 → r ≤ 103/1000
  atZero : y/10000 ≤ slackZero y r
  atNegL : y/10000 ≤ slackNegL y r
  atMinusL : y/10000 ≤ slackMinusL y r
  atMinusP : y/10000 ≤ slackMinusP y r
  atPlusP : y ≤ 1/4 → y/10000 ≤ slackPlusP y r
  atPlusP' : 225/1000 ≤ y → y/10000 ≤ slackPlusP' y r
  atPlusL : y/10000 ≤ slackPlusL y r
  atPosL : y ≤ 1/4 → y/10000 ≤ slackPosL y r
  atPosL' : 225/1000 ≤ y → y/10000 ≤ slackPosL' y r

lemma certified {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 736/1000) :
    Certified y (ratio y) := by
  unfold ratio
  rcases le_or_gt y (1/4) with hh|hh
  · rw [ite_eq_left hh]
    exact ⟨hy,hu,by linarith,by linarith,by intro; linarith,by intro; linarith,
      slackZero_00 hy hh,slackNegL_00 hy hh,slackMinusL_00 hy hh,
      slackMinusP_00 hy hh,fun _ => slackPlusP_00 hy hh,
      fun ht => slackPlusP'_00 (by linarith) hh,slackPlusL_00 hy hh,
      fun _ => slackPosL_00 hy hh, fun ht => slackPosL'_00 (by linarith) hh⟩
  rw [ite_eq_right (not_le.mpr hh)]
  have hm : y ≤ 92/125 := by linarith
  refine ⟨hy,hu,by linarith,by linarith,by intro; linarith,by intro; linarith,
    slackZero_10 hh.le hm,slackNegL_10 hh.le hm,slackMinusL_10 hh.le hm,
    slackMinusP_10 hh.le hm,fun hn => (hh.not_ge hn).elim,
    fun _ => slackPlusP'_10 hh.le hm,slackPlusL_10 hh.le hm,
    fun hn => (hh.not_ge hn).elim,fun _ => ?_⟩
  rcases le_total y (1/2) with hn|hn
  · exact slackPosL'_10 hh.le hn
  · exact slackPosL'_11 hn hm

def phi (r : ℝ) : ℝ := 2*arctan r

lemma den_pos (r : ℝ) : 0 < den r := by unfold den; positivity

lemma sa_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sa r := by unfold sa; positivity

namespace Certified
variable {y r : ℝ} (a : Certified y r)
include a

lemma ca_pos : 0 < ca r := by unfold ca; nlinarith only [a.hr,a.hv]

lemma sa_pos : 0 ≤ sa r := sa_nonneg a.hr

lemma phi_nonneg : 0 ≤ phi r := by
  unfold phi
  exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr a.hr)

end Certified
end
end Hex5
end

-- FiveTrig.lean
section
/-! The middle branch of the projection bound is exact for a radial tile. -/
namespace Hex5
noncomputable section
open Real

def T : ℝ := 3*π/10

lemma L_pos : 0 < L := by unfold L; positivity
lemma P_pos : 0 < P := by unfold P; positivity
lemma E_pos : 0 < E := by unfold E; positivity
lemma PL : P < L := by unfold P L; linarith [Real.pi_pos]
lemma TP : P ≤ T := by unfold P T; linarith [Real.pi_pos]
lemma TL : T ≤ L := by unfold T L; linarith [Real.pi_pos]
lemma twice_T : 2*T = P+L := by unfold T P L; ring
lemma EL : E = L-P := by unfold E L P; ring
lemma sin_L : sin L = h := Real.sin_pi_div_three
lemma cos_L : cos L = 1/2 := Real.cos_pi_div_three

lemma A_pos : 0 < A := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/5 by positivity)
    (by linarith [Real.pi_pos])
  unfold A
  positivity

lemma A_cos_T : A*cos T = 1/2 := by
  rw [show T = π/2-π/5 by unfold T; ring,Real.cos_pi_div_two_sub]
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/5 by positivity)
    (by linarith [Real.pi_pos])
  unfold A
  field_simp

lemma A_sin_T : A*sin T = D-h := by
  rw [show T = π/2-π/5 by unfold T; ring,Real.sin_pi_div_two_sub,D]
  ring

lemma A_sin_LT : A*sin (L-T) = q := by
  rw [Real.sin_sub,cos_L,sin_L]
  unfold q
  linarith only [A_sin_T,congrArg (fun z => h*z) A_cos_T]

lemma A_cos_LT : A*cos (L-T) = C := by
  rw [Real.cos_sub,cos_L,sin_L]
  unfold C
  linarith only [A_cos_T,congrArg (fun z => h*z) A_sin_T]

lemma qP : (D-h)*cos P - (1/2)*sin P = q := by
  rw [← A_sin_LT, show L-T = T-P by linarith [twice_T],Real.sin_sub]
  linear_combination cos P * A_sin_T.symm + sin P * A_cos_T

lemma CP : (D-h)*sin P + (1/2)*cos P = C := by
  rw [← A_cos_LT, show L-T = T-P by linarith [twice_T],Real.cos_sub]
  linear_combination sin P * A_sin_T.symm + cos P * A_cos_T.symm

def tail (z : ℝ) : ℝ := q*cos z + m*sin z
def mid (s : ℝ) : ℝ := A*sin (T-s)

lemma tail_zero : tail 0 = q := by simp [tail]

lemma mid_P : mid P = q := by
  rw [mid,show T-P = L-T by linarith [twice_T], A_sin_LT]

lemma mid_L : mid L = -q := by
  rw [mid,show T-L = -(L-T) by ring, Real.sin_neg,mul_neg,A_sin_LT]

lemma mid_L_sub (f : ℝ) : mid (L-f) = -q*cos f + C*sin f := by
  rw [mid,show T-(L-f) = f-(L-T) by ring,Real.sin_sub,← A_sin_LT,← A_cos_LT]
  ring

def B (s : ℝ) : ℝ :=
  if s ≤ P then tail (P-s) else if s ≤ L then mid s else -tail (s-L)

lemma B_small {s : ℝ} (hs : s ≤ P) : B s = tail (P-s) := ite_eq_left hs

lemma B_middle {s : ℝ} (hl : P ≤ s) (hu : s ≤ L) : B s = mid s := by
  rcases hl.eq_or_lt with he|he
  · subst s
    rw [B_small le_rfl,sub_self,tail_zero,mid_P]
  rw [B,ite_eq_right (not_le.mpr he),ite_eq_left hu]

lemma B_large {s : ℝ} (hs : L ≤ s) : B s = -tail (s-L) := by
  rcases hs.eq_or_lt with he|he
  · subst s
    rw [B_middle PL.le le_rfl,sub_self,tail_zero,mid_L]
  rw [B,ite_eq_right (not_le.mpr (PL.trans he)),ite_eq_right (not_le.mpr he)]

lemma B_flip (s : ℝ) : B (P+L-s) = -B s := by
  rcases le_or_gt s P with h|h
  · rw [B_small h,B_large (by linarith : L ≤ P+L-s),show P+L-s-L=P-s by ring]
  rcases le_or_gt s L with h'|h'
  · rw [B_middle h.le h',B_middle (by linarith : P ≤ P+L-s) (by linarith)]
    unfold mid
    rw [show T-(P+L-s) = -(T-s) by linarith [twice_T],Real.sin_neg,mul_neg]
  rw [B_large h'.le,B_small (by linarith : P+L-s ≤ P),neg_neg,
    show P-(P+L-s)=s-L by ring]

end
end Hex5
end

-- FiveRate.lean
section
/-! Half-angle coordinates for the direction assigned to a tile. -/
namespace Hex5
noncomputable section
open Real

lemma phi_lt_pi (r : ℝ) : phi r < π := by
  unfold phi
  linarith [Real.arctan_lt_pi_div_two r]

lemma cos_phi (r : ℝ) : cos (phi r)*den r = ca r := by
  rw [phi,Real.cos_two_mul,Real.cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
  unfold den ca
  have h : 0 < 1+r^2 := by positivity
  field_simp
  ring

lemma sin_phi (r : ℝ) : sin (phi r)*den r = sa r := by
  rw [phi,Real.sin_two_mul,Real.cos_arctan,Real.sin_arctan]
  unfold den sa
  have h : 0 < 1+r^2 := by positivity
  have hs : 0 < √(1+r^2) := by positivity
  field_simp
  rw [Real.sq_sqrt h.le]

lemma cos_phi_add (r t : ℝ) :
    cos (phi r+t)*den r = ca r*cos t-sa r*sin t := by
  rw [Real.cos_add,← cos_phi,← sin_phi]
  ring

lemma cos_phi_sub (r t : ℝ) :
    cos (phi r-t)*den r = ca r*cos t+sa r*sin t := by
  rw [Real.cos_sub,← cos_phi,← sin_phi]
  ring

lemma sin_phi_add (r t : ℝ) :
    sin (phi r+t)*den r = sa r*cos t+ca r*sin t := by
  rw [Real.sin_add,← cos_phi,← sin_phi]
  ring

lemma sin_phi_sub (r t : ℝ) :
    sin (phi r-t)*den r = sa r*cos t-ca r*sin t := by
  rw [Real.sin_sub,← cos_phi,← sin_phi]
  ring

lemma phi_small {y r : ℝ} (a : Certified y r) : phi r ≤ π/6 := by
  by_contra! hh
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (phi_lt_pi _).le hh
  rw [show cos (π/6) = h from Real.cos_pi_div_six] at hc
  have hm := mul_lt_mul_of_pos_right (hc.trans h_bounds.2) (den_pos r)
  rw [cos_phi,ca,den] at hm
  nlinarith only [hm,a.hr,a.hv]

end
end Hex5
end

-- FiveHarmonic.lean
section
/-! A linear combination of sine and cosine is controlled by its two endpoint
    values on any interval of length less than π. -/
namespace Hex5
noncomputable section
open Real

def Good (y u v : ℝ) : Prop := u ≤ v ∧ (u = v → y = 0)

lemma good_lt {y u v : ℝ} (h : u < v) : Good y u v :=
  ⟨h.le,fun e => (h.ne e).elim⟩

lemma good_margin {y u v d : ℝ} (hy : 0 ≤ y) (hd : 0 < d)
    (h : y/10000 ≤ (v-u)*d) : Good y u v := by
  constructor
  · have hs : 0 ≤ v-u := (mul_nonneg_iff_of_pos_right hd).mp
      (le_trans (by positivity) h)
    exact sub_nonneg.mp hs
  · intro e
    rw [e,sub_self,zero_mul] at h
    linarith

def Harmonic (F : ℝ → ℝ) : Prop :=
  ∀ a b t, F t * sin (b-a) = F a * sin (b-t) + F b * sin (t-a)

lemma harmonic_line (x y : ℝ) : Harmonic (fun t => x*cos t+y*sin t) := by
  intro a b t
  simp only [Real.sin_sub]
  ring

lemma harmonic_first_pos (f : ℝ) : Harmonic (fun t => tail (P-(t-f))) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_first_neg (f : ℝ) : Harmonic (fun t => tail (P-(f-t))) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_mid_pos (f : ℝ) : Harmonic (fun t => mid (t-f)) := by
  intro a b t
  simp only [mid,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_mid_neg (f : ℝ) : Harmonic (fun t => mid (f-t)) := by
  intro a b t
  simp only [mid,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_last_pos (f : ℝ) : Harmonic (fun t => -tail (t-f-L)) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma harmonic_last_neg (f : ℝ) : Harmonic (fun t => -tail (f-t-L)) := by
  intro a b t
  simp only [tail,Real.sin_sub,Real.cos_sub]
  ring

lemma interpolate {F G : ℝ → ℝ} (hf : Harmonic F) (hg : Harmonic G)
    {a b t y : ℝ} (ha : Good y (F a) (G a)) (hb : Good y (F b) (G b))
    (hu : a ≤ t) (hv : t ≤ b) (hl : b-a < π) : Good y (F t) (G t) := by
  rcases hu.eq_or_lt with he|hu
  · exact he ▸ ha
  rcases hv.eq_or_lt with he|hv
  · exact he.symm ▸ hb
  have h₀ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hl
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hv) (by linarith)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hu) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hb.1 h₂.le
  constructor
  · apply (mul_le_mul_iff_left₀ h₀).mp
    rw [hf a b t,hg a b t]
    exact add_le_add (mul_le_mul_of_nonneg_right ha.1 h₁.le) h₃
  · intro ht
    apply ha.2
    have he := hf a b t
    rw [ht, hg a b t] at he
    exact le_antisymm ha.1 ((mul_le_mul_iff_left₀ h₁).mp (by linarith only [he,h₃]))

end
end Hex5
end

-- FiveEdge.lean
section
/-! Elementary numerical estimates needed at the breakpoints. -/
namespace Hex5
noncomputable section
open Real

lemma q_pos : 0 < q := by linarith [q_bounds.1]

lemma tail_const :
    847/1000 ≤ q*cos P+m*sin P ∧ m*cos P-q*sin P ≤ 6434/10000 := by
  have h₁ := mul_le_mul q_bounds.1.le cosP_bounds.1.le (by norm_num) q_pos.le
  have h₂ := mul_le_mul q_bounds.1.le sinP_bounds.1.le (by norm_num) q_pos.le
  unfold m
  constructor <;> linarith only [h₁,h₂,sinP_bounds.1,cosP_bounds.2]

lemma edge_const :
    -(1336/10000) ≤ q*cos E-m*sin E ∧ 10551/10000 ≤ q*sin E+m*cos E := by
  have h₁ := mul_le_mul q_bounds.1.le cosE_bounds.1.le (by norm_num) q_pos.le
  have h₂ := mul_le_mul q_bounds.1.le sinE_bounds.1.le (by norm_num) q_pos.le
  unfold m
  constructor <;> linarith only [h₁,h₂,cosE_bounds.1,sinE_bounds.2]

lemma DH_bound : 1845/1000 ≤ h*D+1/2 := by nlinarith only [h_bounds.1,D_bounds.1]

lemma Arc.gap_nonneg {x y : ℝ} (a : Arc x y) : 0 ≤ gapPoly y := by
  have := a.hy
  unfold gapPoly
  positivity

lemma Certified.phi_le {y r : ℝ} (a : Certified y r) (hφ : phi r ≤ E) :
    y ≤ 1/4 := by
  by_contra! hn
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi a.phi_nonneg
    (show E ≤ π by unfold E; linarith [Real.pi_pos]) hφ
  have hm := mul_lt_mul_of_pos_right (cosE_bounds.1.trans_le hc) (den_pos r)
  rw [cos_phi,ca,den] at hm
  nlinarith only [hm,a.low hn.le]

lemma Certified.phi_ge {y r : ℝ} (a : Certified y r) (hφ : E ≤ phi r) :
    225/1000 ≤ y := by
  by_contra! hn
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi E_pos.le (phi_lt_pi _).le hφ
  have hm := mul_lt_mul_of_pos_right (hc.trans_lt cosE_bounds.2) (den_pos r)
  rw [cos_phi,ca,den] at hm
  nlinarith only [hm,a.hr,a.high hn.le]

lemma Certified.phi_ca {y r : ℝ} (a : Certified y r) :
    0 ≤ ca r/2-h*sa r := by
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := phi r+L)
    (by linarith [a.phi_nonneg,L_pos,Real.pi_pos])
    (by unfold L; linarith [phi_small a])
  have hm := mul_nonneg hc (den_pos r).le
  rw [cos_phi_add,cos_L,sin_L] at hm
  linarith only [hm]

lemma Certified.phi_cp {y r : ℝ} (a : Certified y r) :
    0 ≤ cos P*ca r-sin P*sa r := by
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := phi r+P)
    (by linarith [a.phi_nonneg,P_pos,Real.pi_pos])
    (by unfold P; linarith [phi_small a,Real.pi_pos])
  have hm := mul_nonneg hc (den_pos r).le
  rw [cos_phi_add] at hm
  linarith only [hm]

end
end Hex5
end

-- FiveSlacks.lean
section
/-! Pass from the rational certificates to the actual trigonometric constants. -/
namespace Hex5
noncomputable section
open Real

lemma Arc.gap_mul {x y u v : ℝ} (a : Arc x y) (hu : u ≤ v) (hv : 0 ≤ v) :
    gapPoly y*u ≤ (D-x)*v :=
  (mul_le_mul_of_nonneg_left hu a.gap_nonneg).trans (mul_le_mul_of_nonneg_right a.gap_bound hv)

namespace Arc
variable {x y r : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma scaled_zero :
    y/10000 ≤ (q*cos P+m*sin P)*ca r-(m*cos P-q*sin P)*sa r-(x-h)*den r := by
  have ht := b.atZero
  unfold slackZero at ht
  have hv : x-h ≤ 6883/10000-gapPoly y := by linarith only [a.gap_bound,D_bounds.2,h_bounds.1]
  linarith only [ht, mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right tail_const.1 b.ca_pos.le,
    mul_le_mul_of_nonneg_right tail_const.2 b.sa_pos]

lemma scaled_negL :
    y/10000 ≤ ((D-x)/2+h*y)*den r+q*2*r^2-m*sa r := by
  have ht := b.atNegL
  unfold slackNegL at ht
  have hv : gapPoly y/2+866/1000*y ≤ (D-x)/2+h*y :=
    add_le_add (by linarith only [a.gap_bound]) (mul_le_mul_of_nonneg_right h_bounds.1.le a.hy)
  unfold m
  linarith only [ht,mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_minusL :
    y/10000 ≤ -q*2*r^2-C*sa r+(D-x)*(ca r/2+h*sa r)+y*(h*ca r-sa r/2) := by
  have ht := b.atMinusL
  unfold slackMinusL at ht
  have hp := a.gap_mul
    (show ca r/2+866/1000*sa r ≤ ca r/2+h*sa r by
      linarith only [mul_le_mul_of_nonneg_right h_bounds.1.le b.sa_pos])
    (by have := b.ca_pos; have := b.sa_pos; have := h_pos; positivity)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_bounds.1.le b.ca_pos.le) a.hy
  linarith only [ht,hp,hh,mul_le_mul_of_nonneg_right C_bounds.2.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg r)]

lemma scaled_minusP :
    y/10000 ≤ q*2*r^2-C*sa r+(D-x)*(cos P*ca r+sin P*sa r)+y*(sin P*ca r-cos P*sa r) := by
  have ht := b.atMinusP
  unfold slackMinusP at ht
  have hp := a.gap_mul (add_le_add
    (mul_le_mul_of_nonneg_right cosP_bounds.1.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right sinP_bounds.1.le b.sa_pos))
    (by have := b.ca_pos; have := b.sa_pos
        have : 0 < cos P := by linarith [cosP_bounds.1]
        have : 0 < sin P := by linarith [sinP_bounds.1]
        positivity)
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_right sinP_bounds.1.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right cosP_bounds.2.le b.sa_pos)) a.hy
  linarith only [ht,hp,hh,mul_le_mul_of_nonneg_right C_bounds.2.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_plusP :
    slackPlusP y r ≤ q*2*r^2+C*sa r+
      (D-x)*(cos P*ca r-sin P*sa r)-y*(sin P*ca r+cos P*sa r) := by
  have hp := a.gap_mul (sub_le_sub
    (mul_le_mul_of_nonneg_right cosP_bounds.1.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right sinP_bounds.2.le b.sa_pos)) b.phi_cp
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right sinP_bounds.2.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right cosP_bounds.2.le b.sa_pos)) a.hy
  unfold slackPlusP
  linarith only [hp,hh,mul_le_mul_of_nonneg_right C_bounds.1.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_plusP' (hs : E ≤ phi r) :
    y/10000 ≤ q*2*r^2+C*sa r+(D-x)*(cos P*ca r-sin P*sa r)
      -y*(sin P*ca r+cos P*sa r)+cos E*sa r-sin E*ca r := by
  have ht := b.atPlusP' (b.phi_ge hs)
  unfold slackPlusP' at ht
  linarith only [ht,a.scaled_plusP b,
    mul_le_mul_of_nonneg_right cosE_bounds.1.le b.sa_pos,
    mul_le_mul_of_nonneg_right sinE_bounds.2.le b.ca_pos.le]

lemma scaled_plusL :
    y/10000 ≤ -q*2*r^2+(h*D+1/2)*sa r+(D-x)*(ca r/2-h*sa r)-y*(h*ca r+sa r/2) := by
  have ht := b.atPlusL
  unfold slackPlusL at ht
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_bounds.2.le b.ca_pos.le) a.hy
  linarith only [ht,hh,mul_nonneg (sub_nonneg.mpr a.upper) b.phi_ca,
    mul_le_mul_of_nonneg_right DH_bound b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg r)]

lemma scaled_posL (hs : phi r ≤ E) :
    y/10000 ≤ q*2*r^2+C*sa r+((D-x)/2-h*y)*den r := by
  have ht := b.atPosL (b.phi_le hs)
  unfold slackPosL at ht
  have hv : gapPoly y/2-8661/10000*y ≤ (D-x)/2-h*y :=
    sub_le_sub (by linarith only [a.gap_bound]) (mul_le_mul_of_nonneg_right h_bounds.2.le a.hy)
  linarith only [ht,mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right C_bounds.1.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_posL' (hs : E ≤ phi r) :
    y/10000 ≤ (q*cos E-m*sin E)*ca r+(q*sin E+m*cos E)*sa r+
      q*den r+((D-x)/2-h*y)*den r := by
  have ht := b.atPosL' (b.phi_ge hs)
  unfold slackPosL' at ht
  have hv : gapPoly y/2-8661/10000*y ≤ (D-x)/2-h*y :=
    sub_le_sub (by linarith only [a.gap_bound]) (mul_le_mul_of_nonneg_right h_bounds.2.le a.hy)
  linarith only [ht,mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right edge_const.1 b.ca_pos.le,
    mul_le_mul_of_nonneg_right edge_const.2 b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (den_pos r).le]

end Arc
end
end Hex5
end

-- FiveEnvelope.lean
section
/-! The symmetric, strictly decreasing envelope for the angular displacement. -/
namespace Hex5
noncomputable section
open Real

lemma tail_P_bounds : 847/1000 ≤ tail P ∧ tail P < h := by
  constructor
  · exact tail_const.1
  have hc := mul_le_mul_of_nonneg_left cosP_bounds.2.le q_pos.le
  unfold tail m
  linarith only [hc,q_bounds.2,sinP_bounds.2,h_bounds.1]

lemma tail_L_lt : tail L < 1 := by
  rw [tail,cos_L,sin_L]
  unfold m
  linarith only [q_bounds.2,h_bounds.2]

lemma tail_inc {s t : ℝ} (hu : 0 ≤ s) (hv : t ≤ L) (hst : s < t) : tail s < tail t := by
  have hs : 0 < sin ((t-s)/2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by unfold L at hv; linarith [Real.pi_pos])
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ (t+s)/2 by linarith) (show L ≤ π by unfold L; linarith [Real.pi_pos])
    (by linarith)
  rw [cos_L] at hc
  have he : 0 < m*cos ((t+s)/2)-q*sin ((t+s)/2) := by
    unfold m
    linarith only [hc,q_bounds.2,
      mul_le_mul_of_nonneg_left (Real.sin_le_one ((t+s)/2)) q_pos.le]
  have hb := mul_pos hs he
  apply sub_pos.mp
  rw [show tail t-tail s = q*(cos t-cos s)+m*(sin t-sin s) by unfold tail; ring,
    Real.cos_sub_cos, Real.sin_sub_sin]
  linarith only [hb]

lemma mid_dec {s t : ℝ} (hu : P ≤ s) (hv : t ≤ L) (hst : s < t) : mid t < mid s := by
  unfold mid
  apply mul_lt_mul_of_pos_left _ A_pos
  apply sub_pos.mp
  rw [Real.sin_sub_sin]
  unfold P at hu
  unfold L at hv
  unfold T
  have hp := Real.pi_pos
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith)))
    (Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith,by linarith⟩))

private lemma join_dec {F : ℝ → ℝ} {a b c : ℝ}
    (f : ∀ {s t : ℝ}, a ≤ s → t ≤ b → s < t → F t < F s)
    (g : ∀ {s t : ℝ}, b ≤ s → t ≤ c → s < t → F t < F s)
    {s t : ℝ} (hu : a ≤ s) (hv : t ≤ c) (hst : s < t) : F t < F s := by
  rcases le_or_gt t b with h|h
  · exact f hu h hst
  rcases le_or_gt b s with h'|h'
  · exact g h' hv hst
  exact (g le_rfl hv h).trans (f hu le_rfl h')

lemma B_dec {s t : ℝ} (hu : 0 ≤ s) (hv : t ≤ 2*L) (hst : s < t) : B t < B s := by
  refine join_dec (F := B) (b := L)
    (fun {a b} ha hb hab => ?_) (fun {a b} ha hb hab => ?_) hu hv hst
  · refine join_dec (F := B) (b := P)
      (fun {c d} hc hd hcd => ?_) (fun {c d} hc hd hcd => ?_) ha hb hab
    · rw [B_small hd,B_small (hcd.le.trans hd)]
      exact tail_inc (by linarith) (by linarith [PL]) (by linarith)
    · rw [B_middle (hc.trans hcd.le) hd,B_middle hc (hcd.le.trans hd)]
      exact mid_dec hc hd hcd
  · rw [B_large (ha.trans hab.le),B_large ha,neg_lt_neg_iff]
    exact tail_inc (by linarith) (by linarith) (by linarith)

lemma B_pair {d e : ℝ} (hd' : d ≤ 2*L)
    (he' : e ≤ 2*L) (hb : 0 ≤ B d+B e)
    (hlo : h-D ≤ B d) : d+e ≤ P+L := by
  have hcap : d ≤ P+L := by
    by_contra! hh
    have hn := B_dec (by linarith [P_pos,L_pos] : 0 ≤ P+L) hd' hh
    rw [B_large (by linarith [P_pos] : L ≤ P+L), add_sub_cancel_right] at hn
    linarith only [hlo,hn,tail_P_bounds.1,h_bounds.1,D_bounds.2]
  by_contra! hh
  have hn := B_dec (sub_nonneg.mpr hcap) he' (by linarith : P+L-d < e)
  rw [B_flip] at hn
  linarith

end
end Hex5
end

-- FiveNodes.lean
section
/-! Bounds at the knots of the four vertex projections and the envelope. -/
namespace Hex5
noncomputable section
open Real

def pos (x y t : ℝ) : ℝ := (x-h)*cos t+(y-1/2)*sin t
def neg (x y t : ℝ) : ℝ := (x-h)*cos t+(y+1/2)*sin t
def hi (x y t : ℝ) : ℝ := x*cos t+(y-1)*sin t
def lo (x y t : ℝ) : ℝ := x*cos t+(y+1)*sin t

lemma dot_phi_sub (a b r t : ℝ) :
    (a*cos (phi r-t)+b*sin (phi r-t))*den r =
      (a*cos t-b*sin t)*ca r + (a*sin t+b*cos t)*sa r := by
  rw [add_mul,mul_assoc,mul_assoc b,cos_phi_sub,sin_phi_sub]
  ring

lemma dot_phi_add (a b r t : ℝ) :
    (a*cos (phi r+t)+b*sin (phi r+t))*den r =
      (a*cos t+b*sin t)*ca r + (b*cos t-a*sin t)*sa r := by
  rw [add_mul,mul_assoc,mul_assoc b,cos_phi_add,sin_phi_add]
  ring

lemma pos_phi_P (x y r : ℝ) :
    (q-pos x y (phi r+P))*den r =
      q*2*r^2+C*sa r+(D-x)*(cos P*ca r-sin P*sa r)-y*(sin P*ca r+cos P*sa r) := by
  have e₁ : (x-h)*cos P+(y-1/2)*sin P = q-(D-x)*cos P+y*sin P := by
    linarith only [qP]
  have e₂ : (y-1/2)*cos P-(x-h)*sin P = -C+(D-x)*sin P+y*cos P := by
    linarith only [CP]
  rw [pos,sub_mul,dot_phi_add,e₁,e₂,den,ca]
  ring

namespace Arc
variable {x y r : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma at_zero : Good y (x-h) (tail (P-phi r)) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_zero b).trans
  apply le_of_eq
  rw [tail,Real.cos_sub,Real.sin_sub,← cos_phi,← sin_phi]
  ring

lemma at_negL : Good y (x/2-h*y-h) (-tail (phi r)) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_negL b).trans
  apply le_of_eq
  conv_rhs => rw [tail,sub_mul,neg_mul,add_mul,mul_assoc,mul_assoc m,cos_phi,sin_phi]
  unfold ca den q
  ring

lemma at_posL (hs : phi r ≤ E) : Good y (x/2+h*y-h) (mid (L-phi r)) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_posL b hs).trans
  apply le_of_eq
  conv_rhs => rw [mid_L_sub,sub_mul,add_mul,mul_assoc,mul_assoc C,cos_phi,sin_phi]
  unfold ca den q
  ring

lemma at_posL' (hs : E ≤ phi r) : Good y (x/2+h*y-h) (tail (P-(L-phi r))) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_posL' b hs).trans
  apply le_of_eq
  conv_rhs => rw [show P-(L-phi r)=phi r-E by linarith only [EL],tail,sub_mul,dot_phi_sub]
  unfold q
  ring

lemma at_minusL : Good y (neg x y (phi r-L)) (-q) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_minusL b).trans
  apply le_of_eq
  conv_rhs => rw [neg,sub_mul,dot_phi_sub,cos_L,sin_L]
  unfold q C den ca
  ring

lemma at_minusP : Good y (neg x y (phi r-P)) q := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_minusP b).trans
  apply le_of_eq
  have e₁ : (x-h)*cos P-(y+1/2)*sin P = q-(D-x)*cos P-y*sin P := by
    linarith only [qP]
  have e₂ : (x-h)*sin P+(y+1/2)*cos P = C-(D-x)*sin P+y*cos P := by
    linarith only [CP]
  conv_rhs => rw [neg,sub_mul,dot_phi_sub,e₁,e₂,den]
  unfold ca
  ring

lemma at_plusP (hs : phi r ≤ E) : Good y (pos x y (phi r+P)) q := by
  apply good_margin a.hy (den_pos r)
  rw [pos_phi_P]
  exact (b.atPlusP (b.phi_le hs)).trans (a.scaled_plusP b)

lemma at_plusP' (hs : E ≤ phi r) : Good y (hi x y (phi r+P)) q := by
  have he : hi x y (phi r+P) = pos x y (phi r+P)-sin (phi r-E) := by
    rw [hi,pos,show phi r-E = phi r+P-L by linarith only [EL],
      Real.sin_sub,cos_L,sin_L]
    ring
  apply good_margin a.hy (den_pos r)
  rw [he,sub_sub_eq_add_sub,add_sub_right_comm,add_mul,pos_phi_P,sin_phi_sub]
  linarith only [a.scaled_plusP' b hs]

lemma at_plusL : Good y (hi x y (phi r+L)) (-q) := by
  apply good_margin a.hy (den_pos r)
  apply (a.scaled_plusL b).trans
  apply le_of_eq
  conv_rhs => rw [hi,sub_mul,dot_phi_add,cos_L,sin_L]
  unfold q den ca
  ring

end Arc
end
end Hex5
end

-- FiveOuterNodes.lean
section
/-! Bounds at the three outer endpoints. -/
namespace Hex5
noncomputable section
open Real

lemma tail_mono {s t : ℝ} (hu : 0 ≤ s) (hv : t ≤ L) (hst : s ≤ t) : tail s ≤ tail t := by
  rcases hst.eq_or_lt with h|h
  · rw [h]
  exact (tail_inc hu hv h).le

lemma tail_lt_one {s : ℝ} (hu : 0 ≤ s) (hv : s ≤ L) : tail s < 1 :=
  (tail_mono hu le_rfl hv).trans_lt tail_L_lt

lemma cos_two_L : cos (2*L) = -(1/2) := by
  rw [Real.cos_two_mul,cos_L]
  norm_num

lemma sin_two_L : sin (2*L) = h := by
  rw [Real.sin_two_mul,cos_L,sin_L]
  ring

namespace Arc
variable {x y r : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma at_left : Good y (lo x y (-(π/2))) (-tail (phi r- -(π/2)-L)) := by
  apply good_lt
  rw [lo,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
  have hs : tail (phi r- -(π/2)-L) < 1 := by
    apply tail_lt_one <;> unfold L <;> linarith [phi_small b,b.phi_nonneg,Real.pi_pos]
  linarith only [hs,a.hy]

lemma at_phi : Good y (pos x y (phi r)) (tail P) := by
  apply good_lt
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [b.phi_nonneg,Real.pi_pos]) (by linarith [Real.pi_pos]) (phi_small b)
  rw [Real.sin_pi_div_six] at hs
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi b.phi_nonneg (phi_lt_pi _).le
  have hm := mul_le_mul_of_nonneg_left (Real.cos_le_one (phi r))
    (show 0 ≤ x-h by linarith [a.lower,h_bounds.2])
  have hh := mul_le_mul_of_nonneg_right a.y_bound hs0
  unfold pos
  linarith only [hm,hh,hs,a.upper,h_bounds.1,D_bounds.2,tail_P_bounds.1]

lemma at_right : Good y (hi x y (2*L)) (-tail (2*L-phi r-L)) := by
  apply good_lt
  rw [hi,cos_two_L,sin_two_L,show 2*L-phi r-L = L-phi r by ring]
  have hn : 0 ≤ L-phi r := by unfold L; linarith [phi_small b,Real.pi_pos]
  rcases le_or_gt y (1/2) with hy|hy
  · have hs := tail_lt_one hn (by linarith [b.phi_nonneg])
    have hh := mul_le_mul_of_nonneg_left hy h_pos.le
    linarith only [hs,hh,h_bounds.1,a.lower]
  have hf : E ≤ phi r := by
    by_contra! h
    linarith only [b.phi_le h.le,hy]
  have ht := tail_mono hn PL.le (by linarith only [hf,EL])
  linarith only [ht,tail_P_bounds.2,a.cone]

end Arc
end
end Hex5
end

-- FiveSectors.lean
section
/-! Interpolate on angular sectors cut out by vertex switches and the knots
    of the comparison function. -/
namespace Hex5
noncomputable section
open Real

lemma pos_L (x y : ℝ) : pos x y L = x/2+h*y-h := by
  rw [pos,cos_L,sin_L]
  ring

lemma hi_L (x y : ℝ) : hi x y L = x/2+h*y-h := by
  rw [hi,cos_L,sin_L]
  ring

lemma neg_negL (x y : ℝ) : neg x y (-L) = x/2-h*y-h := by
  rw [neg,cos_neg,sin_neg,cos_L,sin_L]
  ring

lemma lo_negL (x y : ℝ) : lo x y (-L) = x/2-h*y-h := by
  rw [lo,cos_neg,sin_neg,cos_L,sin_L]
  ring

lemma pos_zero (x y : ℝ) : pos x y 0 = x-h := by simp [pos]
lemma neg_zero (x y : ℝ) : neg x y 0 = x-h := by simp [neg]

lemma harmonic_neg (x y : ℝ) : Harmonic (neg x y) := harmonic_line (x-h) (y+1/2)
lemma harmonic_pos (x y : ℝ) : Harmonic (pos x y) := harmonic_line (x-h) (y-1/2)
lemma harmonic_lo (x y : ℝ) : Harmonic (lo x y) := harmonic_line x (y+1)
lemma harmonic_hi (x y : ℝ) : Harmonic (hi x y) := harmonic_line x (y-1)

namespace Arc
variable {x y r t : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma sector_lo (hu : -(π/2) ≤ t) (hv : t ≤ -L) :
    Good y (lo x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ phi r-t by linarith [L_pos]),
    B_large (by linarith)]
  refine interpolate (harmonic_lo x y) (harmonic_last_neg (phi r))
    (a.at_left b) ?_ hu hv (by linarith [Real.pi_pos,L_pos])
  rw [lo_negL,show phi r- -L-L = phi r by ring]
  exact a.at_negL b

lemma sector_neg (hu : -L ≤ t) (hv : t ≤ 0) :
    Good y (neg x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ phi r-t by linarith)]
  rcases le_or_gt t (phi r-L) with hl|hl
  · rw [B_large (by linarith : L ≤ phi r-t)]
    refine interpolate (harmonic_neg x y) (harmonic_last_neg (phi r))
      ?_ ?_ hu hl (by linarith [phi_lt_pi r])
    · rw [neg_negL,show phi r- -L-L = phi r by ring]
      exact a.at_negL b
    · rw [show phi r-(phi r-L)-L = 0 by ring,tail_zero]
      exact a.at_minusL b
  rcases le_or_gt t (phi r-P) with hn|hn
  · rw [B_middle (by linarith : P ≤ phi r-t) (by linarith)]
    refine interpolate (harmonic_neg x y) (harmonic_mid_neg (phi r))
      ?_ ?_ hl.le hn (by unfold P L; linarith [Real.pi_pos])
    · rw [show phi r-(phi r-L) = L by ring,mid_L]
      exact a.at_minusL b
    · rw [show phi r-(phi r-P) = P by ring,mid_P]
      exact a.at_minusP b
  rw [B_small (by linarith : phi r-t ≤ P)]
  refine interpolate (harmonic_neg x y) (harmonic_first_neg (phi r))
    ?_ ?_ hn.le hv (by unfold P; linarith [Real.pi_pos])
  · rw [show P-(phi r-(phi r-P)) = 0 by ring,tail_zero]
    exact a.at_minusP b
  · rw [neg_zero,sub_zero]
    exact a.at_zero b

lemma sector_pos (hu : 0 ≤ t) (hv : t ≤ L) :
    Good y (pos x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  rcases le_or_gt t (phi r) with hl|hl
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),
      B_small (by unfold P; linarith [phi_small b,Real.pi_pos] : phi r-t ≤ P)]
    refine interpolate (harmonic_pos x y) (harmonic_first_neg (phi r))
      ?_ ?_ hu hl (by linarith [phi_lt_pi r])
    · rw [pos_zero,sub_zero]
      exact a.at_zero b
    · rw [sub_self,sub_zero]
      exact a.at_phi b
  rw [abs_of_nonneg (sub_nonneg.mpr hl.le)]
  rcases le_total (phi r) E with hs|hs
  · rcases le_or_gt t (phi r+P) with hn|hn
    · rw [B_small (by linarith : t-phi r ≤ P)]
      refine interpolate (harmonic_pos x y) (harmonic_first_pos (phi r))
        ?_ ?_ hl.le hn (by unfold P; linarith [Real.pi_pos])
      · rw [sub_self,sub_zero]
        exact a.at_phi b
      · rw [show P-(phi r+P-phi r) = 0 by ring,tail_zero]
        exact a.at_plusP b hs
    rw [B_middle (by linarith : P ≤ t-phi r) (by linarith)]
    refine interpolate (harmonic_pos x y) (harmonic_mid_pos (phi r))
      ?_ ?_ hn.le hv (by unfold P L; linarith [Real.pi_pos])
    · rw [show phi r+P-phi r = P by ring,mid_P]
      exact a.at_plusP b hs
    · rw [pos_L]
      exact a.at_posL b hs
  rw [B_small (by linarith [EL] : t-phi r ≤ P)]
  refine interpolate (harmonic_pos x y) (harmonic_first_pos (phi r))
    ?_ ?_ hl.le hv (by unfold L; linarith [Real.pi_pos])
  · rw [sub_self,sub_zero]
    exact a.at_phi b
  · rw [pos_L]
    exact a.at_posL' b hs

lemma sector_hi (hu : L ≤ t) (hv : t ≤ 2*L) :
    Good y (hi x y t) (B |t-phi r|) := by
  have hp := b.phi_nonneg
  have hf : phi r ≤ L := by unfold L; linarith [phi_small b,Real.pi_pos]
  rw [abs_of_nonneg (show 0 ≤ t-phi r by linarith)]
  rcases le_or_gt (phi r+L) t with hl|hl
  · rw [B_large (by linarith : L ≤ t-phi r)]
    refine interpolate (harmonic_hi x y) (harmonic_last_pos (phi r))
      ?_ (a.at_right b) hl hv (by unfold L; linarith [Real.pi_pos])
    rw [show phi r+L-phi r-L = 0 by ring,tail_zero]
    exact a.at_plusL b
  rcases le_total (phi r) E with hs|hs
  · rw [B_middle (by linarith [EL] : P ≤ t-phi r) (by linarith)]
    refine interpolate (harmonic_hi x y) (harmonic_mid_pos (phi r))
      ?_ ?_ hu hl.le (by linarith [phi_lt_pi r])
    · rw [hi_L]
      exact a.at_posL b hs
    · rw [show phi r+L-phi r = L by ring,mid_L]
      exact a.at_plusL b
  rcases le_or_gt t (phi r+P) with hn|hn
  · rw [B_small (by linarith : t-phi r ≤ P)]
    refine interpolate (harmonic_hi x y) (harmonic_first_pos (phi r))
      ?_ ?_ hu hn (by unfold P; linarith [Real.pi_pos])
    · rw [hi_L]
      exact a.at_posL' b hs
    · rw [show P-(phi r+P-phi r) = 0 by ring,tail_zero]
      exact a.at_plusP' b hs
  rw [B_middle (by linarith : P ≤ t-phi r) (by linarith)]
  refine interpolate (harmonic_hi x y) (harmonic_mid_pos (phi r))
    ?_ ?_ hn.le hl.le (by unfold P L; linarith [Real.pi_pos])
  · rw [show phi r+P-phi r = P by ring,mid_P]
    exact a.at_plusP' b hs
  · rw [show phi r+L-phi r = L by ring,mid_L]
    exact a.at_plusL b

end Arc
end
end Hex5
end

-- FiveAngle.lean
section
/-! The projection inequality holds in every direction that can occur in a
    separating pair. Equality requires the actual center to be (D,0). -/
namespace Hex5
noncomputable section
open Real

lemma Good.weaken {y u v w : ℝ} (h : Good y v w) (hc : u ≤ v) : Good y u w :=
  ⟨hc.trans h.1,fun he => h.2 (by linarith only [he,hc,h.1])⟩

lemma Arc.angle_range {x y t : ℝ} (a : Arc x y)
    (hl : -π ≤ t) (hu : t ≤ π) (hp : 0 < x*cos t+y*sin t) :
    -(π/2) ≤ t ∧ t ≤ 2*L := by
  constructor
  · by_contra! hn
    have hv : π/2 ≤ -t := by linarith
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith) hv
    rw [Real.cos_pi_div_two,Real.cos_neg] at hc
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ -t by linarith [Real.pi_pos]) (by linarith)
    rw [Real.sin_neg] at hs
    linarith only [hp,mul_nonpos_of_nonneg_of_nonpos a.nonneg hc,
      mul_nonneg a.hy hs]
  · by_contra! hn
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [L_pos]) hu hn.le
    rw [cos_two_L] at hc
    have hv : π-t ≤ L := by unfold L at *; linarith
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by unfold L; linarith [Real.pi_pos]) hv
    rw [Real.sin_pi_sub,sin_L] at hs
    linarith only [hp,mul_le_mul_of_nonneg_left hc a.nonneg,
      mul_le_mul_of_nonneg_left hs a.hy,a.cone]

lemma Arc.all_angles {x y r t c : ℝ} (a : Arc x y) (b : Certified y r)
    (hl : -π ≤ t) (hu : t ≤ π) (hp : 0 < x*cos t+y*sin t)
    (hc : c ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hc' : c ≤ x*cos t+y*sin t-|sin t|) :
    |t-phi r| ≤ 2*L ∧ Good y c (B |t-phi r|) := by
  obtain ⟨ht,ht'⟩ := a.angle_range hl hu hp
  constructor
  · rw [abs_le]
    unfold L at ht' ⊢
    constructor <;> linarith [b.phi_nonneg,phi_small b]
  rcases le_or_gt t (-L) with hm|hm
  · apply (a.sector_lo b ht hm).weaken
    unfold lo
    linarith only [hc',neg_le_abs (sin t)]
  rcases le_or_gt t 0 with hz|hz
  · apply (a.sector_neg b hm.le hz).weaken
    unfold neg
    linarith only [hc,neg_le_abs (sin t)]
  rcases le_or_gt t L with hm'|hm'
  · apply (a.sector_pos b hz.le hm').weaken
    unfold pos
    linarith only [hc,le_abs_self (sin t)]
  apply (a.sector_hi b hm'.le ht').weaken
  unfold hi
  linarith only [hc',le_abs_self (sin t)]

theorem angle_bound {x y u v t c : ℝ} (a : Arc u v)
    (hs : 0 < x*cos t+y*sin t → x*cos t+y*sin t ≤ u*cos t+v*sin t ∧
      (x*cos t+y*sin t = u*cos t+v*sin t → x = u ∧ y = v))
    (hp : h-D ≤ c) (hl : -π ≤ t) (hu : t ≤ π)
    (hb : c ≤ x*cos t+y*sin t-h)
    (hc : c ≤ x*cos t+y*sin t-(h*cos t+|sin t|/2))
    (hc' : c ≤ x*cos t+y*sin t-|sin t|) :
    |t-phi (ratio v)| ≤ 2*L ∧ c ≤ B |t-phi (ratio v)| ∧
      (c = B |t-phi (ratio v)| → x = D ∧ y = 0 ∧ v = 0) := by
  have hh : 0 < x*cos t+y*sin t := by linarith only [hp,hb,h_bounds.1,D_bounds.2]
  obtain ⟨he,he'⟩ := hs hh
  let w := u*cos t+v*sin t-(x*cos t+y*sin t)
  obtain ⟨ht,hg⟩ := a.all_angles (c := c+w) (certified a.hy a.y_bound)
    hl hu (hh.trans_le he) (by unfold w; linarith only [hc])
      (by unfold w; linarith only [hc'])
  have hw : c ≤ c+w := le_add_of_nonneg_right (sub_nonneg.mpr he)
  refine ⟨ht,hw.trans hg.1,fun eq => ?_⟩
  have hz := hg.2 (by linarith only [hw,eq,hg.1])
  have heq : w = 0 := by linarith only [hw,eq,hg.1]
  obtain ⟨hx,hy⟩ := he' (sub_eq_zero.mp heq).symm
  exact ⟨hx.trans (a.x_at_zero hz),hy.trans hz,hz⟩

end
end Hex5
end

-- FiveFrame.lean
section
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
      rw [he] at e ⊢ <;> assumption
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
end

-- FiveExact.lean
section
/-! Express a contained tile in a canonical frame. The sign records whether
we reflected the second body coordinate. All projection bounds refer to
the original world direction. -/

namespace Hex5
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
end Hex5
end

-- FiveSeparate.lean
section
/-! Full-dimensional convex hexagons with disjoint interiors admit a weak
separating line. Normalize its linear functional to a unit direction. -/

namespace Hex5
open Real Set
noncomputable section

private lemma mix_bound {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hx : |x| ≤ h) (hy : |y| ≤ h) : |a*x+b*y| ≤ h := by
  calc
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = a*|x| + b*|y| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*h + b*h := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = h := by rw [← add_mul,hs,one_mul]

lemma Tile.convex_body (w : Tile) : Convex ℝ w.body := by
  intro p hp r hr a b ha hb hs
  have ed : a • p + b • r - w.c = a • (p-w.c) + b • (r-w.c) := by
    rw [smul_sub,smul_sub]
    have c : a • w.c + b • w.c = w.c := by rw [← add_smul,hs,one_smul]
    rw [sub_add_sub_comm,c]
  have ex (u v : ℝ × ℝ) : X w.θ (a • u + b • v) = a*X w.θ u + b*X w.θ v := by
    simp only [X,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have ey (u v : ℝ × ℝ) : Y w.θ (a • u + b • v) = a*Y w.θ u + b*Y w.θ v := by
    simp only [Y,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  change shell (X w.θ _) (Y w.θ _)
  rw [ed,ex,ey]
  obtain ⟨hp₁,hp₂,hp₃⟩ := hp
  obtain ⟨hr₁,hr₂,hr₃⟩ := hr
  refine ⟨mix_bound ha hb hs hp₁ hr₁,?_,?_⟩
  · convert mix_bound ha hb hs hp₂ hr₂ using 2
    ring
  · convert mix_bound ha hb hs hp₃ hr₃ using 2
    ring

lemma Tile.center_interior (w : Tile) : w.c ∈ interior w.body := by
  let f (p : ℝ × ℝ) := X w.θ (p-w.c)
  let g (p : ℝ × ℝ) := Y w.θ (p-w.c)
  let S := {p | |f p| < h ∧ |f p/2+h*g p| < h ∧ |f p/2-h*g p| < h}
  refine mem_interior.mpr ⟨S,?_,?_,?_⟩
  · exact fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · have hf : Continuous f := by unfold f X; fun_prop
    have hg : Continuous g := by unfold g Y; fun_prop
    exact (isOpen_lt hf.abs continuous_const).inter
      ((isOpen_lt (by fun_prop : Continuous (fun p => |f p/2+h*g p|)) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous (fun p => |f p/2-h*g p|)) continuous_const))
  · simp [S,f,g,X,Y,h_pos]

private lemma unit_angle {x y : ℝ} (hxy : x^2+y^2 = 1) :
    ∃ a : ℝ, cos a = x ∧ sin a = y := by
  have ⟨hl,hu⟩ := abs_le_of_sq_le_sq' (a := x) (b := 1)
    (by nlinarith [sq_nonneg y]) (by norm_num)
  have hcos := Real.cos_arccos hl hu
  have hsin : sin (arccos x) = |y| := by
    rw [Real.sin_arccos, show 1-x^2 = y^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with hy|hy
  · exact ⟨arccos x,hcos,hsin.trans (abs_of_nonneg hy)⟩
  · exact ⟨-arccos x,by rw [cos_neg,hcos],by rw [sin_neg,hsin,abs_of_nonpos hy,neg_neg]⟩

private lemma normal_dir (f : (ℝ × ℝ) →L[ℝ] ℝ) {p q : ℝ × ℝ} (hlt : f p < f q) :
    ∃ a d : ℝ, 0 < d ∧ ∀ z, f z = d * X a z := by
  let b := f (1,0)
  let c := f (0,1)
  have ev (z : ℝ × ℝ) : f z = z.1*b+z.2*c := by
    calc
      _ = f (z.1 • ((1,0):ℝ × ℝ) + z.2 • ((0,1):ℝ × ℝ)) :=
        congrArg f (by ext <;> simp)
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hpos : 0 < b^2+c^2 := by
    by_contra! neg
    have hb : b = 0 := by nlinarith [sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg b]
    rw [ev p,ev q,hb,hc] at hlt
    linarith
  let d := √(b^2+c^2)
  have hd : 0 < d := sqrt_pos.mpr hpos
  have hsq : d^2 = b^2+c^2 := sq_sqrt hpos.le
  have hunit : (b/d)^2+(c/d)^2=1 := by field_simp; linarith
  obtain ⟨a,hb,hc⟩ := unit_angle hunit
  refine ⟨a,d,hd,fun z => ?_⟩
  rw [ev z,X,hb,hc]
  field_simp

theorem separate (u v : Tile) (hd : Disjoint (interior u.body) (interior v.body)) :
    ∃ a : ℝ, 0 ≤ low u a + low v (a+π) := by
  obtain ⟨f,k,hv,hu⟩ := geometric_hahn_banach_open_open v.convex_body.interior
    isOpen_interior u.convex_body.interior isOpen_interior hd.symm
  obtain ⟨a,d,hpos,he⟩ := normal_dir f ((hv _ v.center_interior).trans (hu _ u.center_interior))
  have hU : u.body ⊆ {z | k ≤ f z} := by
    refine subset_closure.trans ?_
    rw [← u.convex_body.closure_interior_eq_closure_of_nonempty_interior ⟨_,u.center_interior⟩]
    exact closure_minimal (fun z hz => (hu z hz).le) (isClosed_le continuous_const f.continuous)
  have hV : v.body ⊆ {z | f z ≤ k} := by
    refine subset_closure.trans ?_
    rw [← v.convex_body.closure_interior_eq_closure_of_nonempty_interior ⟨_,v.center_interior⟩]
    exact closure_minimal (fun z hz => (hv z hz).le) (isClosed_le f.continuous continuous_const)
  have h₁ : k/d ≤ low u a := by
    apply le_csInf (s := X a '' u.body) ⟨_, u.c, interior_subset u.center_interior, rfl⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [div_le_iff₀ hpos,mul_comm,← he]
    exact hU hp
  have h₂ : -(k/d) ≤ low v (a+π) := by
    apply le_csInf (s := X (a+π) '' v.body) ⟨_, v.c, interior_subset v.center_interior, rfl⟩
    rintro _ ⟨p,hp,rfl⟩
    have hn : X (a+π) p = -X a p := by
      rw [X,X,cos_add_pi,sin_add_pi]
      ring
    rw [hn,neg_le_neg_iff, le_div_iff₀ hpos,mul_comm,← he]
    exact hV hp
  exact ⟨a,by linarith⟩

end
end Hex5
end

-- FiveMark.lean
section
/-! Turn local projection inequalities into pairwise angular constraints. -/
namespace Hex5
open Real
noncomputable section

def Fixed (w : Tile) (r α : ℝ) : Prop :=
  R^2 ≤ r^2 ∧ w.body = {p | shell (X α p-D) (Y α p)}

structure Mark (w : Tile) (r : ℝ) where
  angle : ℝ
  bound : ∀ a, low w a ≤ D-h ∧
    (h-D ≤ low w a → ∃ d : ℝ, cos (a-angle) = cos d ∧ sin (a-angle) = sin d ∧
      |d| ≤ 2*L ∧ low w a ≤ B |d| ∧
      (low w a = B |d| → Fixed w r angle))

lemma fixed_at_zero {w : Tile} {r θ ε x y v : ℝ}
    (he : ε=1 ∨ ε= -1) (hv : (x+h)^2+(y+1/2)^2 ≤ r^2)
    (hb : ∀ p, p ∈ w.body ↔ shell (X θ p-x) (ε*Y θ p-y))
    (hz : x = D ∧ y = 0 ∧ v = 0) : Fixed w r (θ+ε*phi (ratio v)) := by
  obtain ⟨rfl,rfl,rfl⟩ := hz
  have hp : phi (ratio 0) = 0 := by simp [ratio,phi]
  rw [hp,mul_zero,add_zero]
  constructor
  · rw [zero_add,D_sq] at hv
    exact hv
  ext p
  change p ∈ w.body ↔ shell (X θ p - D) (Y θ p)
  rw [hb,sub_zero]
  rcases he with rfl|rfl
  · rw [one_mul]
  rw [neg_one_mul,shell,shell,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
  exact and_congr_right (fun _ => and_comm)

lemma mark_exists {w : Tile} {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (hf : Fits w r) : Nonempty (Mark w r) := by
  obtain ⟨x,y,θ,ε,hε,hy,hc,hv,hb,hn⟩ := canonical_exact hf
  have hv' := hv.trans (pow_le_pow_left₀ hr hR 2)
  obtain ⟨u,v,ar,hg⟩ := radial_extension hy hc hv'
  refine ⟨⟨θ+ε*phi (ratio v),?_⟩⟩
  intro a
  obtain ⟨t,ht,ht',hc',hs',hl,h₁,h₂⟩ := hn a
  refine ⟨by linarith only [hl,center_bound hy hc hv' t],fun hp =>
    ⟨ε*(t-phi (ratio v)),?_,?_,?_⟩⟩
  · rw [← sub_sub,hc']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.cos_neg]
  · rw [← sub_sub,hs']
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul,Real.sin_neg]
  rw [abs_mul,show |ε| = 1 by rcases hε with rfl|rfl <;> norm_num,one_mul]
  obtain ⟨hg₁,hg₂,hg₃⟩ := angle_bound ar (hg t) hp ht ht' hl h₁ h₂
  exact ⟨hg₁,hg₂,fun he => fixed_at_zero hε hv hb (hg₃ he)⟩

lemma Mark.separation {w v : Tile} {r : ℝ} (s : Mark w r) (t : Mark v r)
    (hd : Disjoint (interior w.body) (interior v.body)) :
    cos (s.angle-t.angle) ≤ cos (2*π/5) ∧
      (cos (s.angle-t.angle) = cos (2*π/5) → Fixed w r s.angle) := by
  obtain ⟨a,ha⟩ := separate w v hd
  have hlo : h-D ≤ low w a := by linarith only [ha,(t.bound (a+π)).1]
  obtain ⟨d,cd,sd,hd',bd,ed⟩ := (s.bound a).2 hlo
  obtain ⟨e,ce,se,he',be,_⟩ := (t.bound (a+π)).2
    (by linarith only [ha,(s.bound a).1])
  have hsum := B_pair hd' he' (by linarith only [ha,bd,be]) (hlo.trans bd)
  have hsub : |e-d| ≤ |d|+|e| := by
    rw [abs_sub_comm]
    exact abs_sub d e
  have hmax : P+L ≤ π := by unfold P L; linarith [Real.pi_pos]
  have heq : cos (s.angle-t.angle) = -cos |e-d| := by
    have he : a+π-t.angle-(a-s.angle) = s.angle-t.angle+π := by ring
    rw [Real.cos_abs,Real.cos_sub e d,← ce,← cd,← se,← sd,← Real.cos_sub,he,
      Real.cos_add_pi,neg_neg]
  have heq' : cos (2*π/5) = -cos (P+L) := by
    rw [show 2*π/5=π-(P+L) by unfold P L; ring,Real.cos_pi_sub]
  rw [heq,heq']
  constructor
  · exact neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hmax
      (hsub.trans hsum))
  intro hcontact
  have hh : |d|+|e| = P+L := by
    rcases hsum.eq_or_lt with h|h
    · exact h
    have hn := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hmax (hsub.trans_lt h)
    linarith only [hn,hcontact]
  have hf : B |e| = -B |d| := by
    rw [show |e| = P+L-|d| by linarith only [hh],B_flip]
  exact ed (by linarith only [ha,hf,bd,be])

end
end Hex5
end

-- FiveCycle.lean
section
/-! Angular capacity and rigidity by partitioning a turn into five arcs. -/
namespace Hex5
open Real
noncomputable section

namespace Angular
def a : ℝ := 2*π/5
lemma ap : 0 < a := by unfold a; positivity
lemma half : a ≤ π := by unfold a; linarith [pi_pos]
lemma full : 5*a = 2*π := by unfold a; ring

def norm (x : ℝ) : ℝ := toIcoMod (show 0 < 2*π by positivity) 0 x
lemma norm_range (x : ℝ) : 0 ≤ norm x ∧ norm x < 2*π := by
  simpa only [norm,zero_add,Set.mem_Ico] using
    toIcoMod_mem_Ico (show 0 < 2*π by positivity) 0 x
lemma cos_norm (x : ℝ) : cos (norm x) = cos x := by
  simp only [norm,toIcoMod,zsmul_eq_mul,cos_sub_int_mul_two_pi]
lemma sin_norm (x : ℝ) : sin (norm x) = sin x := by
  simp only [norm,toIcoMod,zsmul_eq_mul,sin_sub_int_mul_two_pi]

def label (x : ℝ) : Fin 5 :=
  ⟨⌊norm x/a⌋₊,by
    rw [Nat.floor_lt (div_nonneg (norm_range x).1 ap.le),div_lt_iff₀ ap]
    norm_num only [Nat.cast_ofNat]
    linarith [full,(norm_range x).2]⟩

lemma label_range (x : ℝ) :
    (label x).val * a ≤ norm x ∧ norm x < ((label x).val+1:ℝ) * a := by
  exact ⟨(le_div_iff₀ ap).mp (Nat.floor_le (div_nonneg (norm_range x).1 ap.le)),
         (div_lt_iff₀ ap).mp (Nat.lt_floor_add_one (norm x/a))⟩

lemma diff (x y : ℝ) : cos (norm x - norm y) = cos (x-y) := by
  rw [cos_sub,cos_sub,cos_norm,cos_norm,sin_norm,sin_norm]

lemma gap {t : ℝ} (ht : 0 ≤ t) (hc : cos t ≤ cos a) : a ≤ t := by
  by_contra! h
  exact (not_lt.mpr hc) (cos_lt_cos_of_nonneg_of_le_pi ht half h)

lemma inject {n : ℕ} {f : Fin n → ℝ}
    (hs : ∀ i j, i ≠ j → cos (f i-f j) ≤ cos a) :
    Function.Injective (fun i => label (f i)) := by
  intro i j he
  change label (f i)=label (f j) at he
  by_contra hn
  have hi := label_range (f i)
  have hj := label_range (f j)
  rw [he] at hi
  have hh := hs i j hn
  rw [←diff,←cos_abs] at hh
  have hlt : |norm (f i)-norm (f j)| < a := by
    rw [abs_lt]
    constructor <;> linarith [hi.1,hi.2,hj.1,hj.2]
  exact (not_lt.mpr (gap (abs_nonneg _) hh)) hlt

end Angular
open Angular

theorem five_capacity {n : ℕ} (f : Fin n → ℝ)
    (hs : ∀ i j, i ≠ j → cos (f i-f j) ≤ cos (2*π/5)) : n ≤ 5 := by
  simpa using Fintype.card_le_of_injective _ (Angular.inject (f := f) hs)

theorem five_cycle (f : Fin 5 → ℝ)
    (hs : ∀ i j, i ≠ j → cos (f i-f j) ≤ cos (2*π/5)) :
    ∃ φ : ℝ, ∃ σ : Equiv.Perm (Fin 5), ∀ i : Fin 5,
      cos (f (σ i)) = cos (φ+2*π/5*(i.val:ℝ)) ∧
      sin (f (σ i)) = sin (φ+2*π/5*(i.val:ℝ)) := by
  let e := Equiv.ofBijective (fun i => label (f i))
    (Finite.injective_iff_bijective.mp (Angular.inject (f := f) hs))
  let σ := e.symm
  let b := fun i => Angular.norm (f (σ i))
  have range (i : Fin 5) : (i.val:ℝ)*a ≤ b i ∧ b i < ((i.val:ℝ)+1)*a := by
    have eq : label (f (σ i))=i := e.apply_symm_apply i
    have hr := label_range (f (σ i))
    rw [eq] at hr
    exact hr
  have step {i j : Fin 5} (lt : i < j) : a ≤ b j - b i := by
    have hc := hs _ _ (σ.injective.ne lt.ne.symm)
    rw [←Angular.diff] at hc
    apply gap _ hc
    have hij : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    have hh := mul_le_mul_of_nonneg_right hij ap.le
    change 0 ≤ b j-b i
    linarith [(range i).2,(range j).1]
  have w : a ≤ 2*π - (b 4-b 0) := by
    apply gap
    · have ht : b 4 < 2*π := (norm_range _).2
      have hb : 0 ≤ b 0 := (norm_range _).1
      linarith
    rw [cos_two_pi_sub]
    unfold b
    rw [Angular.diff]
    exact hs _ _ (σ.injective.ne (by decide))
  have h01 := step (i:=0) (j:=1) (by decide)
  have h12 := step (i:=1) (j:=2) (by decide)
  have h23 := step (i:=2) (j:=3) (by decide)
  have h34 := step (i:=3) (j:=4) (by decide)
  have hb (i : Fin 5) : b i=b 0+a*(i.val:ℝ) := by
    fin_cases i <;> norm_num <;> linarith! only [full,w,h01,h12,h23,h34]
  refine ⟨b 0,σ,fun i => ?_⟩
  change _ = cos (b 0+a*(i.val:ℝ)) ∧ _ = sin (b 0+a*(i.val:ℝ))
  rw [← hb]
  exact ⟨(cos_norm _).symm,(sin_norm _).symm⟩

theorem five_neighbor (f : Fin 5 → ℝ)
    (hs : ∀ i j, i ≠ j → cos (f i-f j) ≤ cos (2*π/5)) (i : Fin 5) :
    ∃ j, i ≠ j ∧ cos (f i-f j) = cos (2*π/5) := by
  obtain ⟨φ,σ,hσ⟩ := five_cycle f hs
  obtain ⟨k,rfl⟩ := σ.surjective i
  have adj {u v : Fin 5} (hne : u ≠ v)
      (hd : (u.val:ℝ)-(v.val:ℝ) = 1 ∨ (v.val:ℝ)-(u.val:ℝ) = 1) :
      ∃ j, σ u ≠ j ∧ cos (f (σ u)-f j) = cos (2*π/5) := by
    refine ⟨σ v,σ.injective.ne hne,?_⟩
    rw [cos_sub,(hσ u).1,(hσ v).1,(hσ u).2,(hσ v).2,← cos_sub]
    rcases hd with hd|hd
    · congr 1
      linear_combination (2*π/5)*hd
    · rw [←cos_neg (2*π/5)]
      congr 1
      linear_combination -(2*π/5)*hd
  fin_cases k
  · exact adj (v:=1) (by decide) (by norm_num)
  · exact adj (v:=2) (by decide) (by norm_num)
  · exact adj (v:=3) (by decide) (by norm_num)
  · exact adj (v:=4) (by decide) (by norm_num)
  · exact adj (v:=3) (by decide) (by norm_num)

theorem five_impossible (f : Fin 5 → ℝ)
    (hs : ∀ i j, i ≠ j → cos (f i-f j) < cos (2*π/5)) : False := by
  obtain ⟨j,hj,he⟩ := five_neighbor f (fun i j h => (hs i j h).le) 0
  exact (hs 0 j hj).ne he

end
end Hex5
end

-- FiveLower.lean
section
/-! The radius lower bound, capacity and equality classification. -/
namespace Hex5
open Real

lemma marks_apart {n : ℕ} {r : ℝ} {W : Fin n → Tile}
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body))
    (M : ∀ i, Mark (W i) r) (i j : Fin n) (hne : i ≠ j) :
    cos ((M i).angle-(M j).angle) ≤ cos (2*π/5) :=
  ((M i).separation (M j) (disj i j hne)).1

theorem five_bound {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ R) (W : Fin n → Tile)
    (fits : ∀ i, Fits (W i) r)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    n ≤ 5 := by
  let M := fun i => Classical.choice (mark_exists hr hle (fits i))
  exact five_capacity (fun i => (M i).angle) (marks_apart disj M)

theorem five_lower {r : ℝ} (hr : 0 ≤ r) (W : Fin 5 → Tile)
    (fits : ∀ i, Fits (W i) r)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    R ≤ r := by
  rcases le_total R r with h|h
  · exact h
  let M := fun i => Classical.choice (mark_exists hr h (fits i))
  obtain ⟨j,hj,he⟩ := five_neighbor (fun i => (M i).angle) (marks_apart disj M) 0
  have hf := ((M 0).separation (M j) (disj _ _ hj)).2 he
  nlinarith only [hr,hf.1]

theorem five_fixed (W : Fin 5 → Tile) (fits : ∀ i, Fits (W i) R)
    (disj : ∀ i j, i ≠ j → Disjoint (interior (W i).body) (interior (W j).body)) :
    ∃ f : Fin 5 → ℝ, (∀ i j, i ≠ j → cos (f i-f j) ≤ cos (2*π/5)) ∧
      ∀ i, (W i).body = {p | shell (X (f i) p-D) (Y (f i) p)} := by
  have hr : 0 ≤ R := by linarith [R_bounds.1]
  let M := fun i => Classical.choice (mark_exists hr le_rfl (fits i))
  refine ⟨fun i => (M i).angle,marks_apart disj M,fun i => ?_⟩
  obtain ⟨j,hj,he⟩ := five_neighbor (fun i => (M i).angle) (marks_apart disj M) i
  exact (((M i).separation (M j) (disj _ _ hj)).2 he).2

end Hex5
end

-- FiveRadical.lean
section
/-! Reduction of the geometric radius to its radical form. -/
namespace Hex5
open Real

theorem shift_sq : (D-h)^2 = (5+2*√5)/20 := by
  have hs : 0 < sin (π/5) := fifth_sin_pos
  have hc : cos (π/5)^2 = (3+√5)/8 := by
    rw [cos_pi_div_five]
    linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hi : sin (π/5)^2 = (5-√5)/8 := by linarith [sin_sq_add_cos_sq (π/5)]
  rw [D_shift,div_pow,div_eq_div_iff (by positivity) (by norm_num),mul_pow,hc,hi]
  linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem mixed_term : 4*h*(D-h) = √(3+6/√5) := by
  have he : (4*h*(D-h))^2 = 3+6/√5 := by
    rw [mul_pow,mul_pow,shift_sq,h_sq]
    have hg : 6/√5 = 6*√5/5 := by
      apply (div_eq_iff (by positivity : √5 ≠ (0:ℝ))).mpr
      linarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    rw [hg]; ring
  have hh : 0 < D-h := by linarith [shift_precise.1]
  have hp := h_pos
  rw [←he,sqrt_sq (by positivity)]

theorem R_closed : R = √(7/2+√5/10+√(3+6/√5)) := by
  rw [R,← mixed_term]
  congr 1
  linarith only [shift_sq,h_sq]

end Hex5
end

-- FiveHexagons.lean
section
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
  simp only [Tile.body,mem_ofPred_eq,move,e]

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
  rw [e,g,mem_ofPred_eq,radial_mem]
  simp only [X,Y,(hσ i).1,(hσ i).2]

end
end Hex5
end

/-! Transport of reflection-symmetric planar regions through arbitrary Euclidean
isometries and equivalence of open and closed disk constraints. -/
namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def vec (x y : ℝ) : Plane := !₂[x,y]
def coord (p : Plane) : ℝ × ℝ := (p 0, p 1)
def hor (a : ℝ) (z : ℝ × ℝ) := z.1 * cos a + z.2 * sin a
def ver (a : ℝ) (z : ℝ × ℝ) := z.2 * cos a - z.1 * sin a

def region (P : ℝ → ℝ → Prop) (c : ℝ × ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  {z | P (hor a (z-c)) (ver a (z-c))}

lemma vec_zero (x y : ℝ) : vec x y 0 = x := rfl
lemma vec_one (x y : ℝ) : vec x y 1 = y := rfl
lemma coord_vec (z : ℝ × ℝ) : coord (vec z.1 z.2) = z := rfl

lemma point_ext {p q : Plane} (h : p 0 = q 0) (k : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h
  · exact k

lemma dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma preserved (e : Plane ≃ᵢ Plane) (p q : Plane) :
    (e p 0 - e q 0)^2 + (e p 1 - e q 1)^2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [← dist_sq, ← dist_sq, e.dist_eq]

lemma direction {x y : ℝ} (h : x^2+y^2=1) : ∃ a : ℝ, cos a = x ∧ sin a = y := by
  have hx := Real.cos_arccos (x:=x) (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
  have hy : sin (arccos x) = |y| := by
    rw [Real.sin_arccos, show 1-x^2=y^2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with h'|h'
  · exact ⟨arccos x, hx, hy.trans (abs_of_nonneg h')⟩
  · exact ⟨-arccos x, by rw [cos_neg,hx], by rw [sin_neg,hy,abs_of_nonpos h',neg_neg]⟩

lemma frame_sq (a : ℝ) (z : ℝ × ℝ) :
    hor a z ^ 2 + ver a z ^ 2 = z.1^2+z.2^2 := by
  unfold hor ver
  linear_combination (z.1^2+z.2^2) * Real.sin_sq_add_cos_sq a

/-- Two distance comparisons determine one coordinate and the magnitude
of the other, even if the isometry reverses orientation. -/
lemma axis_coords (e : Plane ≃ᵢ Plane) (o : Plane) :
    ∃ a : ℝ, ∀ p : Plane, hor a (coord (e p) - coord (e o)) = p 0-o 0 ∧
      (ver a (coord (e p) - coord (e o)))^2 = (p 1-o 1)^2 := by
  let w := vec (o 0+1) (o 1)
  have h : (e w 0-e o 0)^2 + (e w 1-e o 1)^2 = 1 := by
    rw [preserved]
    dsimp only [w,vec_zero,vec_one]
    ring
  obtain ⟨a,hc,hs⟩ := direction h
  refine ⟨a, fun p => ?_⟩
  have hp := preserved e p o
  have hw : (e p 0-e w 0)^2 + (e p 1-e w 1)^2 =
      (p 0-(o 0+1))^2+(p 1-o 1)^2 := preserved e p w
  have hx : hor a (coord (e p) - coord (e o)) = p 0-o 0 := by
    simp only [hor, coord, Prod.fst_sub, Prod.snd_sub, hc, hs]
    linear_combination (hp - hw + h)/2
  refine ⟨hx, ?_⟩
  have hk := frame_sq a (coord (e p) - coord (e o))
  rw [hx] at hk
  simp only [coord, Prod.fst_sub, Prod.snd_sub] at hk ⊢
  linarith only [hp,hk]

lemma region_image_iff {s : Set Plane} {P : ℝ → ℝ → Prop} (o : Plane)
    (hbase : ∀ p, p ∈ s ↔ P (p 0 - o 0) (p 1 - o 1))
    (hsym : ∀ x y, P x y ↔ P x (-y)) (e : Plane ≃ᵢ Plane) :
    ∃ c a, ∀ z : Plane, z ∈ e '' s ↔ coord z ∈ region P c a := by
  obtain ⟨a,ha⟩ := axis_coords e o
  refine ⟨coord (e o), a, fun z => ?_⟩
  have hb (p : Plane) : p ∈ s ↔ coord (e p) ∈ region P (coord (e o)) a := by
    obtain ⟨hx,hy⟩ := ha p
    rw [hbase, region, mem_ofPred_eq, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h
    · rw [h]
    · rw [h]
      exact hsym _ _
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (hb p).mp hp
  · intro hz
    exact ⟨e.symm z, (hb _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply z⟩
end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

def point (z : ℝ × ℝ) : Plane := vec z.1 z.2
def rot (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (hor a z,ver a z)
lemma coord_point (z : ℝ × ℝ) : coord (point z) = z := rfl
lemma point_coord (p : Plane) : point (coord p) = p := point_ext rfl rfl

lemma rot_sub (a : ℝ) (z w : ℝ × ℝ) : rot a (z-w) = rot a z - rot a w := by
  apply Prod.ext <;> simp only [rot,hor,ver,Prod.fst_sub,Prod.snd_sub] <;> ring

lemma rot_inv (a : ℝ) (z : ℝ × ℝ) : rot a (rot (-a) z) = z := by
  apply Prod.ext
  · simp only [rot,hor,ver,sin_neg,cos_neg]
    linear_combination z.1 * Real.sin_sq_add_cos_sq a
  · simp only [rot,hor,ver,sin_neg,cos_neg]
    linear_combination z.2 * Real.sin_sq_add_cos_sq a

lemma dist_coord (p q : Plane) :
    dist p q ^ 2 = (coord p - coord q).1^2 + (coord p - coord q).2^2 := dist_sq p q

def place (o : Plane) (c : ℝ × ℝ) (a : ℝ) (p : Plane) :=
  point (rot (-a) (coord p - coord o) + c)

def recover (o : Plane) (c : ℝ × ℝ) (a : ℝ) (z : Plane) :=
  point (rot a (coord z - c) + coord o)

lemma recover_place (o : Plane) (c : ℝ × ℝ) (a : ℝ) (p : Plane) :
    recover o c a (place o c a p) = p := by
  rw [recover,place,coord_point,add_sub_cancel_right,rot_inv,sub_add_cancel,point_coord]

lemma place_recover (o : Plane) (c : ℝ × ℝ) (a : ℝ) (p : Plane) :
    place o c a (recover o c a p) = p := by
  have h := rot_inv (-a) (coord p - c)
  rw [neg_neg] at h
  rw [place,recover,coord_point,add_sub_cancel_right,h,sub_add_cancel,point_coord]

lemma place_isometry (o : Plane) (c : ℝ × ℝ) (a : ℝ) :
    Isometry (place o c a) := by
  rw [isometry_iff_dist_eq]
  intro p q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_coord,dist_coord]
  have h : coord (place o c a p) - coord (place o c a q) = rot (-a) (coord p - coord q) := by
    rw [place,place,coord_point,coord_point,add_sub_add_right_eq_sub,
      ← rot_sub, sub_sub_sub_cancel_right]
  rw [h]
  exact frame_sq _ _

def pose (o : Plane) (c : ℝ × ℝ) (a : ℝ) : Plane ≃ᵢ Plane :=
  ⟨⟨place o c a, recover o c a, recover_place o c a, place_recover o c a⟩,
    place_isometry o c a⟩

lemma pose_image_iff {s : Set Plane} {P : ℝ → ℝ → Prop} (o : Plane)
    (hbase : ∀ p, p ∈ s ↔ P (p 0 - o 0) (p 1 - o 1))
    (c : ℝ × ℝ) (a : ℝ) (z : Plane) :
    z ∈ pose o c a '' s ↔ coord z ∈ region P c a := by
  have hh : z ∈ pose o c a '' s ↔ recover o c a z ∈ s := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      change recover _ _ _ (place _ _ _ p) ∈ s
      rwa [recover_place]
    · intro hz
      exact ⟨_,hz,place_recover _ _ _ z⟩
  rw [hh,hbase]
  change P (coord (recover o c a z) - coord o).1 (coord (recover o c a z) - coord o).2 ↔ _
  rw [recover,coord_point,add_sub_cancel_right]
  rfl

end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

/-- Transfer pairwise disjoint images and strict disk constraints for any
shape presented in coordinates around a reflection axis. -/
theorem packing_iff {s : Set Plane} {P : ℝ → ℝ → Prop} (o : Plane)
    (hbase : ∀ p, p ∈ s ↔ P (p 0 - o 0) (p 1 - o 1))
    (hsym : ∀ x y, P x y ↔ P x (-y)) (n : ℕ) (r : ℝ≥0) :
    Nonempty (SquarePacking.Packing n s (SquarePacking.Circle r)) ↔
      ∃ c : Fin n → ℝ × ℝ, ∃ a : Fin n → ℝ,
        (∀ i z, z ∈ region P (c i) (a i) → z.1^2+z.2^2 < (r:ℝ)^2) ∧
        (∀ i j, i ≠ j → Disjoint (region P (c i) (a i)) (region P (c j) (a j))) := by
  constructor
  · rintro ⟨Q⟩
    choose c a ha using fun i => region_image_iff o hbase hsym (Q.embeddings i)
    refine ⟨c, a, ?_, ?_⟩
    · intro i z hz
      exact Q.inside i ((ha i (point z)).mpr hz)
    · intro i j h
      rw [Set.disjoint_left]
      exact fun z hi hj => Set.disjoint_left.mp (Q.disjoint h)
        ((ha i (point z)).mpr hi) ((ha j (point z)).mpr hj)
  · rintro ⟨c,a,hf,hd⟩
    refine ⟨⟨fun i => pose o (c i) (a i),?_,?_⟩⟩
    · intro i j h
      rw [Set.disjoint_left]
      exact fun z hi hj => Set.disjoint_left.mp (hd i j h)
        ((pose_image_iff o hbase _ _ z).mp hi) ((pose_image_iff o hbase _ _ z).mp hj)
    · intro i z hz
      exact hf i (coord z) ((pose_image_iff o hbase _ _ z).mp hz)

/-- A strictly positive optimum makes truncation of negative candidate
radii to zero harmless. -/
theorem transfer_min {S : Set ℝ} {R : ℝ} (hR : 0 < R) (hm : IsLeast S R)
    (F : ℝ≥0 → Prop) (he : ∀ r : ℝ≥0, F r ↔ (r : ℝ) ∈ S) :
    IsLeast {s : ℝ | F (Real.toNNReal s)} R := by
  constructor
  · exact (he _).mpr (by rw [Real.coe_toNNReal _ hR.le]; exact hm.1)
  · intro s hs
    have h := hm.2 ((he _).mp hs)
    rcases le_total 0 s with h'|h'
    · rwa [Real.coe_toNNReal _ h'] at h
    · rw [Real.toNNReal_of_nonpos h', NNReal.coe_zero] at h
      exact False.elim (hR.not_ge h)

end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

lemma extend_point {U : Set (ℝ × ℝ)} (ho : IsOpen U) {z : ℝ × ℝ}
    (hz : z ∈ U) (c : ℝ × ℝ) :
    ∃ t : ℝ, 1 < t ∧ c + t • (z-c) ∈ U := by
  have hc : Continuous (fun t : ℝ => c + t • (z-c)) := by fun_prop
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 1, c + t • (z-c) ∈ U := by
    apply mem_nhdsWithin_of_mem_nhds
    apply (ho.preimage hc).mem_nhds
    simpa [Set.mem_preimage] using hz
  have hx : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  exact (hx.and hv).exists

lemma radial_interior {U K : Set (ℝ × ℝ)} (c : ℝ × ℝ) (ho : IsOpen U)
    (hu : U ⊆ K) (hd : ∀ z ∈ K, ∀ t : ℝ, 0 < t → t < 1 → c + t • (z-c) ∈ U) :
    interior K = U := by
  apply Set.Subset.antisymm _ (interior_maximal hu ho)
  intro z hz
  obtain ⟨t,ht,hw⟩ := extend_point isOpen_interior hz c
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have H := hd _ (interior_subset hw) t⁻¹ (inv_pos.mpr ht0) (inv_lt_one_of_one_lt₀ ht)
  rwa [add_sub_cancel_left, inv_smul_smul₀ ht0.ne', add_sub_cancel] at H

lemma norm_strict {U : Set (ℝ × ℝ)} (ho : IsOpen U) {r : ℝ}
    (h : ∀ z ∈ U, z.1^2 + z.2^2 ≤ r^2) {z : ℝ × ℝ} (hz : z ∈ U) :
    z.1^2 + z.2^2 < r^2 := by
  rcases le_total 0 z.1 with h'|h'
  · obtain ⟨t,ht,hw⟩ := extend_point ho hz (z.1-1,z.2)
    have H := h _ hw
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul,sub_self,mul_zero,add_zero] at H
    have hh : z.1^2 < (z.1-1 + t*(z.1-(z.1-1)))^2 :=
      sq_lt_sq' (by linarith) (by linarith)
    linarith only [H,hh]
  · obtain ⟨t,ht,hw⟩ := extend_point ho hz (z.1+1,z.2)
    have H := h _ hw
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul,sub_self,mul_zero,add_zero] at H
    have hh : z.1^2 < (z.1+1 + t*(z.1-(z.1+1)))^2 := by
      rw [← neg_sq (z.1+1 + t*(z.1-(z.1+1)))]
      exact sq_lt_sq' (by linarith) (by linarith)
    linarith only [H,hh]

/-- A centered strict radial contraction gives the dense interior. An
open subset of the closed disk lies in the corresponding open disk,
including the degenerate zero-radius case. -/
theorem open_disk_iff {U K : Set (ℝ × ℝ)} (c : ℝ × ℝ) (ho : IsOpen U)
    (hu : U ⊆ K) (hd : ∀ z ∈ K, ∀ t : ℝ, 0 < t → t < 1 → c + t • (z-c) ∈ U)
    (r : ℝ) :
    (∀ z ∈ U, z.1^2+z.2^2 < r^2) ↔ ∀ z ∈ K, z.1^2+z.2^2 ≤ r^2 := by
  constructor
  · intro h z hz
    let f := fun t : ℝ => c + t • (z-c)
    have H : Continuous (fun t : ℝ => (f t).1 ^ 2 + (f t).2 ^ 2) := by
      unfold f
      fun_prop
    have hv : ∀ᶠ t : ℝ in 𝓝[<] 1, (f t).1^2 + (f t).2^2 ≤ r^2 := by
      have hlo : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
      have hhi : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
      exact (hlo.and hhi).mono (fun t ht => (h _ (hd z hz t ht.1 ht.2)).le)
    have hb := le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (H.tendsto 1)) hv
    simpa [f] using hb
  · intro h z hz
    exact norm_strict ho (r:=r) (fun p hp => h p (hu hp)) hz

end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

/-- Description of an open and a closed body in coordinates about their
shared center. No assumption on a candidate disk radius is needed. -/
structure Shape (P K : ℝ → ℝ → Prop) : Prop where
  symm : ∀ x y, P x y ↔ P x (-y)
  isOpen : IsOpen {z : ℝ × ℝ | P z.1 z.2}
  sub : ∀ x y, P x y → K x y
  shrink : ∀ x y, K x y → ∀ t : ℝ, 0 < t → t < 1 → P (t*x) (t*y)

namespace Shape
variable {P K : ℝ → ℝ → Prop} (h : Shape P K)
include h
lemma region_open (c : ℝ × ℝ) (a : ℝ) : IsOpen (region P c a) := by
  have hc : Continuous (fun z : ℝ × ℝ => rot a (z-c)) := by
    unfold rot hor ver
    fun_prop
  exact h.isOpen.preimage hc

lemma region_sub (c : ℝ × ℝ) (a : ℝ) : region P c a ⊆ region K c a :=
  fun _ hz => h.sub _ _ hz

lemma region_shrink (c : ℝ × ℝ) (a : ℝ) (z : ℝ × ℝ) (hz : z ∈ region K c a)
    (t : ℝ) (ht : 0 < t) (hu : t < 1) : c + t • (z-c) ∈ region P c a := by
  have hc : hor a (t • (z-c)) = t * hor a (z-c) := by
    simp only [hor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hv : ver a (t • (z-c)) = t * ver a (z-c) := by
    simp only [ver, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [region,mem_ofPred_eq,add_sub_cancel_left,hc,hv]
  exact h.shrink _ _ hz _ ht hu

lemma region_interior (c : ℝ × ℝ) (a : ℝ) : interior (region K c a) = region P c a :=
  radial_interior c (h.region_open c a) (h.region_sub c a) (h.region_shrink c a)

theorem packing_closed_iff {s : Set Plane} (o : Plane)
    (hbase : ∀ p, p ∈ s ↔ P (p 0 - o 0) (p 1 - o 1)) (n : ℕ) (r : ℝ≥0) :
    Nonempty (SquarePacking.Packing n s (SquarePacking.Circle r)) ↔
      ∃ c : Fin n → ℝ × ℝ, ∃ a : Fin n → ℝ,
        (∀ i z, z ∈ region K (c i) (a i) → z.1^2+z.2^2 ≤ (r:ℝ)^2) ∧
        (∀ i j, i ≠ j → Disjoint (region P (c i) (a i)) (region P (c j) (a j))) := by
  rw [packing_iff o hbase h.symm]
  apply exists_congr
  intro c
  apply exists_congr
  intro a
  apply and_congr_left'
  exact forall_congr' fun i => open_disk_iff (c i) (h.region_open _ _)
    (h.region_sub _ _) (h.region_shrink _ _) _
end Shape

lemma abs_scaled {w b t : ℝ} (hb : 0 < b) (hw : |w| ≤ b)
    (ht : 0 < t) (hu : t < 1) : |t*w| < b := by
  rw [abs_mul, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left hw ht.le).trans_lt (mul_lt_of_lt_one_left hb hu)

end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

namespace Hexagons

def H : ℝ := √3 / 2
def strict (x y : ℝ) := |x| < H ∧ |x/2 + H*y| < H ∧ |x/2 - H*y| < H
def closed (x y : ℝ) := |x| ≤ H ∧ |x/2 + H*y| ≤ H ∧ |x/2 - H*y| ≤ H

lemma apothem : 1 / (2 * tan (π/6)) = H := by
  rw [tan_pi_div_six,H]
  have hp : 0 < √(3:ℝ) := by positivity
  field_simp

lemma six_iff (P : Fin 6 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

lemma base (p : Plane) : p ∈ SquarePacking.RegularPolygon 6 1 ↔
    strict (p 0 - (0 : Plane) 0) (p 1 - (0 : Plane) 1) := by
  have h0 : 2*π*((0 : Fin 6).val : ℝ)/6=0 := by norm_num
  have h1 : 2*π*((1 : Fin 6).val : ℝ)/6=π/3 := by norm_num;ring
  have h2 : 2*π*((2 : Fin 6).val : ℝ)/6=π-π/3 := by norm_num;ring
  have h3 : 2*π*((3 : Fin 6).val : ℝ)/6=π := by norm_num;ring
  have h4 : 2*π*((4 : Fin 6).val : ℝ)/6=π+π/3 := by norm_num;ring
  have h5 : 2*π*((5 : Fin 6).val : ℝ)/6=2*π-π/3 := by norm_num;ring
  simp only [SquarePacking.RegularPolygon,mem_ofPred_eq,Nat.cast_ofNat,apothem,six_iff,
    h0,h1,h2,h3,h4,h5,cos_zero,sin_zero,cos_pi_sub,sin_pi_sub,cos_pi,sin_pi,
    cos_add,sin_add,cos_two_pi_sub,sin_two_pi_sub,cos_pi_div_three,sin_pi_div_three,
    strict,abs_lt,H]
  rw [show (0 : Plane) 0 = 0 from rfl, show (0 : Plane) 1 = 0 from rfl, sub_zero, sub_zero]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨⟨by linarith only [d],by linarith only [a]⟩,
      ⟨by linarith only [e],by linarith only [b]⟩,by linarith only [c],by linarith only [f]⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    exact ⟨by linarith only [b],by linarith only [d],by linarith only [e],
      by linarith only [a],by linarith only [c],by linarith only [f]⟩
end Hexagons

end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

namespace Hexagons

lemma shape : Shape strict closed := by
  have hp : 0 < H := by unfold H; positivity
  constructor
  · intro x y
    simp only [strict,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]
    exact and_congr_right' and_comm
  · have h₁ : IsOpen {z : ℝ × ℝ | |z.1| < H} :=
      isOpen_lt continuous_fst.abs continuous_const
    have h₂ : IsOpen {z : ℝ × ℝ | |z.1/2+H*z.2| < H} :=
      isOpen_lt (by fun_prop) continuous_const
    have h₃ : IsOpen {z : ℝ × ℝ | |z.1/2-H*z.2| < H} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h₁.inter (h₂.inter h₃)
  · exact fun _ _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  · intro x y h t ht hu
    refine ⟨abs_scaled hp h.1 ht hu,?_,?_⟩
    · rw [show t*x/2 + H*(t*y) = t*(x/2+H*y) by ring]
      exact abs_scaled hp h.2.1 ht hu
    · rw [show t*x/2 - H*(t*y) = t*(x/2-H*y) by ring]
      exact abs_scaled hp h.2.2 ht hu

/-- This presentation agrees definitionally with the closed bodies
of both the four-tile and five-tile projects. -/
def body (c : ℝ × ℝ) (a : ℝ) : Set (ℝ × ℝ) :=
  {z | closed (hor a (z-c)) (-(z-c).1 * sin a + (z-c).2 * cos a)}

lemma body_eq (c : ℝ × ℝ) (a : ℝ) : body c a = region closed c a := by
  ext z
  simp only [body,region,mem_ofPred_eq,ver]
  rw [show -(z-c).1 * sin a + (z-c).2 * cos a =
      (z-c).2 * cos a - (z-c).1 * sin a by ring]

theorem packing_body_iff (n : ℕ) (r : ℝ≥0) :
    Nonempty (SquarePacking.Packing n (SquarePacking.RegularPolygon 6 1)
      (SquarePacking.Circle r)) ↔
      ∃ c : Fin n → ℝ × ℝ, ∃ a : Fin n → ℝ,
        (∀ i z, z ∈ body (c i) (a i) → (z.1-0)^2+(z.2-0)^2 ≤ (r:ℝ)^2) ∧
        (∀ i j, i ≠ j →
          Disjoint (interior (body (c i) (a i))) (interior (body (c j) (a j)))) := by
  rw [shape.packing_closed_iff _ base]
  simp only [body_eq, shape.region_interior, sub_zero]

end Hexagons

end
end PackingBridge

namespace PackingBridge
noncomputable section
open Set Real Filter
open scoped Topology NNReal

namespace Hexagons

theorem feasible_5_iff (r : ℝ≥0) :
    Nonempty (SquarePacking.Packing 5 (SquarePacking.RegularPolygon 6 1)
      (SquarePacking.Circle r)) ↔
      ∃ W : Fin 5 → Hex5.Tile, Hex5.Packing 0 (r : ℝ) W := by
  rw [packing_body_iff]
  constructor
  · rintro ⟨c,a,hf,hd⟩
    exact ⟨fun i => ⟨c i,a i⟩,r.val_nonneg,hf,hd⟩
  · rintro ⟨W,_,hf,hd⟩
    exact ⟨fun i => (W i).c,fun i => (W i).θ,hf,hd⟩

end Hexagons

end
end PackingBridge

namespace SquarePacking
open Real

theorem hexincir_5_optimal :
    IsLeast {s : ℝ | Nonempty (Packing 5 (RegularPolygon 6 1) (Circle (Real.toNNReal s)))}
      √(7 / 2 + √5 / 10 + √(3 + 6 / √5)) := by
  exact PackingBridge.transfer_min (by positivity) (Hex5.least_radius 0)
    (fun r => Nonempty (Packing 5 (RegularPolygon 6 1) (Circle r)))
    PackingBridge.Hexagons.feasible_5_iff

end SquarePacking
