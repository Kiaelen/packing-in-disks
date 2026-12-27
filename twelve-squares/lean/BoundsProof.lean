import Arithmetic
import Geometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! ## Rect -/
section
namespace Twelve.Ang
open Real

def Good (k r : ℕ) (x : ℝ) (e : Ends) : Prop :=
  uval k (width (pt r) (x-1/2)) ≤ e.low ∧
  (e.high:ℝ) ≤ uval k (width (pt r) (x+1/2))

lemma good_pos {k r l u : ℕ} (hr : 0 < r) {x : ℝ} (hx : pt l ≤ x) (hu : x ≤ pt u) :
    Good k r x (posE k r l u) := by
  constructor
  · apply wid_hi hr
    by_cases h : mid ≤ u
    · rw [pt_dist _ _ h,pt_mid]
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pt_zero]
      have hm := pt_mono (le_of_not_ge h)
      rw [pt_mid] at hm
      linarith
  · apply wid_lo hr
    left
    rw [pt_plus,pt_mid]
    linarith

lemma good_neg {k r u : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ pt u) :
    Good k r (-x) (negE k r u) := by
  constructor
  · have h : width (pt r) (-x-1/2) = 0 :=
      max_eq_right (arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (pt_nonneg r)))
    rw [h,uval_zero]
    simp [negE]
  · apply wid_lo hr
    rcases le_total u mid with h|h
    · left
      rw [pt_dist _ _ h,pt_mid]
      linarith
    · exact Or.inr (Nat.sub_eq_zero_of_le h)

lemma sub_est {a b c : ℕ} (hp : 0 < c) (h : c ≤ a-b) : (c:ℝ) ≤ (a:ℝ)-b := by
  have h' : c + b ≤ a := by omega
  rw [le_sub_iff_add_le]
  exact_mod_cast h'

lemma oneQ_sound {k r : ℕ} {x y : ℝ} {a b : Ends} (hr : 0 < r)
    (ha : Good k r x a) (hb : Good k r y b) :
    (oneQ k a b:ℝ) ≤ uval k (sector (pt r) x y) := by
  rw [sector_value (pt_pos hr),upperEnd,lower,uval_max,uval_zero,uval_sub,
      uval_min,uval_max,uval_sub,uval_sub,uval_half]
  rcases Nat.eq_zero_or_pos (oneQ k a b) with hz|hp
  · rw [hz,Nat.cast_zero]
    exact le_max_right _ _
  apply le_max_of_le_left
  have le1 := sub_est hp (show oneQ k a b ≤ a.high+b.high-2^k from
    (min_le_left _ _).trans (min_le_left _ _))
  have le2 := sub_est hp (show oneQ k a b ≤ 2^k-(a.low+b.low) from
    (min_le_left _ _).trans (min_le_right _ _))
  have le3 := sub_est hp (show oneQ k a b ≤ a.high-a.low from
    (min_le_right _ _).trans (min_le_left _ _))
  have le4 := sub_est hp (show oneQ k a b ≤ b.high-b.low from
    (min_le_right _ _).trans (min_le_right _ _))
  simp only [Nat.cast_add] at le1 le2
  rw [le_sub_iff_add_le,le_min_iff,← le_sub_iff_add_le',← le_sub_iff_add_le',
      max_le_iff,max_le_iff]
  have ⟨h1,h2⟩ := ha
  have ⟨h3,h4⟩ := hb
  constructor <;> constructor <;> linarith

lemma rect_sound {k r l u v w : ℕ} (hr : 0 < r) {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w) :
    (rectScore k r l u v w : ℝ) ≤ uval k (angular ⟨x,y,0⟩ (pt r)) := by
  have a := good_pos (k:=k) hr h1 h2
  have b := good_pos (k:=k) hr h3 h4
  have c := good_neg (k:=k) hr ((pt_nonneg l).trans h1) h2
  have d := good_neg (k:=k) hr ((pt_nonneg v).trans h3) h4
  simp only [rectScore,Nat.cast_add,quarters,uval_add]
  exact add_le_add (oneQ_sound hr a b) (add_le_add (oneQ_sound hr b c)
    (add_le_add (oneQ_sound hr c d) (oneQ_sound hr d a)))
end Twelve.Ang
end

/-! ## First -/
section
namespace Twelve.Ang
open Real

lemma ray_bound {k l u v w : ℕ} {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w)
    (j : ℕ) (hj : 0 < j) :
    (rectScore k (j*unit) l u v w : ℝ) * (π/2) ≤ (2:ℝ)^k * angular (xy x y) (j/100) := by
  have hh := rect_sound (k:=k) (Nat.mul_pos hj (by norm_num [unit] : 0 < unit)) h1 h2 h3 h4
  have hp : pt (j*unit) = (j:ℝ)/100 := by
    unfold pt unit scale
    push_cast
    ring
  rw [hp,uval] at hh
  exact (le_div_iff₀ pi_div_two_pos).mp hh

set_option maxHeartbeats 2500000
theorem evalA_bound {k l u v w : ℕ} {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w) :
    (evalA k l u v w : ℝ) * (π/2) ≤ 10000000000 * (2:ℝ)^k * priceA.score (xy x y) := by
  have h := ray_bound (k:=k) h1 h2 h3 h4
  simp only [priceA,Charge.add,Charge.scale,Charge.arc,evalA,Nat.cast_add,Nat.cast_mul]
  have h20 := h 20 (by decide)
  have h44 := h 44 (by decide)
  have h54 := h 54 (by decide)
  have h56 := h 56 (by decide)
  have h123 := h 123 (by decide)
  have h128 := h 128 (by decide)
  have h136 := h 136 (by decide)
  have h140 := h 140 (by decide)
  have h144 := h 144 (by decide)
  have h149 := h 149 (by decide)
  have h154 := h 154 (by decide)
  have h160 := h 160 (by decide)
  have h166 := h 166 (by decide)
  push_cast at *
  linarith only [h20,h44,h54,h56,h123,h128,h136,h140,h144,h149,h154,h160,h166]

lemma budgetA : priceA.budget + extraMass = 2*π*(119147753785/10000000000) := by
  simp only [priceA,Charge.add,Charge.scale,Charge.arc,extraMass]
  ring

def hasA (x y : ℝ) := (priceA.budget + extraMass)/12 <
  priceA.score (xy x y) + extraMass/3 * flag (xy x y)

lemma norm_pt {u w : ℕ} (h : u*u + w*w ≤ scale*scale) :
    pt u ^ 2 + pt w ^ 2 ≤ 1 := by
  have hp : (0:ℝ) < scale := by norm_num [scale]
  have hc : (u:ℝ)*u + (w:ℝ)*w ≤ (scale:ℝ)*scale := by exact_mod_cast h
  unfold pt
  field_simp
  linarith

theorem safeA_sound {k l u v w : ℕ} {x y : ℝ}
    (h1 : pt l ≤ x) (h2 : x ≤ pt u) (h3 : pt v ≤ y) (h4 : y ≤ pt w)
    (test : safeA k l u v w = true) : hasA x y := by
  have he := evalA_bound (k:=k) h1 h2 h3 h4
  have hx := (pt_nonneg l).trans h1
  have hy := (pt_nonneg v).trans h3
  have hp : 0 < 10000000000 * (2:ℝ)^k := by positivity
  unfold hasA
  rw [budgetA]
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold safeA at test
  rw [decide_eq_true_eq] at test
  split at test
  · next h =>
    have hi : (xy x y).inner :=
      (add_le_add (pow_le_pow_left₀ hx h2 2) (pow_le_pow_left₀ hy h4 2)).trans (norm_pt h)
    have hc : (119147753785:ℝ) * 2^k < 3 * (evalA k l u v w:ℝ) + 4 * 14668361034 * 2^k :=
      by exact_mod_cast test
    rw [flag,if_pos hi,extraMass]
    linarith only [he,mul_lt_mul_of_pos_right hc pi_div_two_pos]
  · next h =>
    have hc : (119147753785:ℝ) * 2^k < 3 * (evalA k l u v w:ℝ) := by
      rw [add_zero] at test
      exact_mod_cast test
    have hv : 0 ≤ (10000000000 * (2:ℝ)^k) * (extraMass/3 * flag (xy x y)) :=
      mul_nonneg hp.le (mul_nonneg (div_nonneg extraMass_pos.le (by norm_num))
        (by unfold flag; split <;> norm_num))
    linarith only [he,mul_lt_mul_of_pos_right hc pi_div_two_pos,hv]
end Twelve.Ang
end

/-! ## Cover -/
section
namespace Twelve.Ang

def Box.has (B : Box) (x y : ℝ) : Prop := pt B.l ≤ x ∧ x ≤ pt B.u ∧ pt B.v ≤ y ∧ y ≤ pt B.w

theorem root_mem {x y : ℝ} (h : zone x y) : root.has x y := by
  have ⟨hy,hx,hb⟩ := h
  norm_num [Box.has,root,unit,pt,scale]
  refine ⟨hy.trans hx,?_,hy,?_⟩
  · nlinarith
  · nlinarith

theorem outside_sound {x y : ℝ} {B : Box} (h : zone x y) (hm : B.has x y)
    (ho : outside B = true) : False := by
  obtain ⟨hl,hu,hv,hw⟩ := hm
  rw [outside,decide_eq_true_eq] at ho
  obtain ⟨hy,hx,hb⟩ := h
  have hp : (0:ℝ) < scale := by norm_num [scale]
  rcases ho with ht|ht
  · have hh : pt B.u < pt B.v := div_lt_div_of_pos_right (by exact_mod_cast ht) hp
    linarith
  · have h' : 5 < pt (B.l+mid)^2 + pt (B.v+mid)^2 := by
      have hc : (5:ℝ)*scale*scale < ((B.l+mid:ℕ):ℝ)*((B.l+mid:ℕ):ℝ)+
          ((B.v+mid:ℕ):ℝ)*((B.v+mid:ℕ):ℝ) := by exact_mod_cast ht
      unfold pt
      field_simp
      linarith
    rw [pt_plus,pt_plus,pt_mid] at h'
    exact (not_lt_of_ge hb) (h'.trans_le (add_le_add
      (pow_le_pow_left₀ (add_nonneg (pt_nonneg _) (by norm_num)) (add_le_add hl (le_refl ((1:ℝ)/2))) 2)
      (pow_le_pow_left₀ (add_nonneg (pt_nonneg _) (by norm_num)) (add_le_add hv (le_refl ((1:ℝ)/2))) 2)))

theorem split_mem {x y : ℝ} {B : Box} (hm : B.has x y) :
    (left B).has x y ∨ (right B).has x y := by
  obtain ⟨hl,hu,hv,hw⟩ := hm
  unfold left right
  split
  · rcases le_total x (pt ((B.l+B.u)/2)) with h|h
    · exact Or.inl ⟨hl,h,hv,hw⟩
    · exact Or.inr ⟨h,hu,hv,hw⟩
  · rcases le_total y (pt ((B.v+B.w)/2)) with h|h
    · exact Or.inl ⟨hl,hu,hv,h⟩
    · exact Or.inr ⟨hl,hu,h,hw⟩

def Covers (p : ℝ → ℝ → Prop) (B : Box) := ∀ x y, zone x y → B.has x y → p x y

theorem glue {p : ℝ → ℝ → Prop} {B : Box} (hl : Covers p (left B))
    (hr : Covers p (right B)) : Covers p B := by
  intro x y h hm
  exact (split_mem hm).elim (hl x y h) (hr x y h)

theorem visit_sound {p : ℝ → ℝ → Prop} {f : Box → Bool} (test : ∀ B, f B = true → Covers p B)
    {n : ℕ} {B : Box} (ok : visit f n B = true) : Covers p B := by
  induction n generalizing B with
  | zero =>
    rw [visit,Bool.or_eq_true] at ok
    exact ok.elim (fun h _ _ hz hm => (outside_sound hz hm h).elim) (test B)
  | succ n ih =>
    rw [visit,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with (h|h)|⟨a,b⟩
    · exact fun _ _ hz hm => (outside_sound hz hm h).elim
    · exact test B h
    · exact glue (ih a) (ih b)

theorem nodeA_sound (B : Box) (h : nodeA B = true) : Covers hasA B :=
  fun _ _ _ hm => safeA_sound hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 h

theorem first_of_cover (h : Covers hasA root) : FirstTest :=
  fun x y hz => h x y hz (root_mem hz)
end Twelve.Ang
end

/-! ## Affine -/
section
namespace Twelve
open Set

/- A first-order enclosure. Both free variables range over [-1,1]. -/

namespace AF
structure Param where
  u : ℝ
  v : ℝ
  hu : |u| ≤ 1
  hv : |v| ≤ 1

def Has (A : AF) (p : Param) (x : ℝ) : Prop :=
  ∃ a b c : ℝ, A.c.Has a ∧ A.dx.Has b ∧ A.dy.Has c ∧ x = a+b*p.u+c*p.v

variable {p : Param} {A B : AF} {x y : ℝ}

lemma const_ok {C : IV} (hc : C.Has x) : (const C).Has p x :=
  ⟨x,0,0,hc,IV.zero,IV.zero,by ring⟩
lemma Has.add (h : A.Has p x) (g : B.Has p y) : (A.add B).Has p (x+y) := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  rcases g with ⟨d,e,f,hd,he,hf,rfl⟩
  exact ⟨_,_,_,ha.add hd,hb.add he,hc.add hf,by ring⟩
lemma Has.neg (h : A.Has p x) : A.neg.Has p (-x) := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,ha.neg,hb.neg,hc.neg,by ring⟩
lemma Has.sub (h : A.Has p x) (g : B.Has p y) : (A.sub B).Has p (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg
lemma Has.left (h : A.Has p x) (B : AF) : (A.join B).Has p x := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,ha.left B.c,hb.left B.dx,hc.left B.dy,rfl⟩
lemma Has.right (A : AF) (h : B.Has p y) : (A.join B).Has p y := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,ha.right A.c,hb.right A.dx,hc.right A.dy,rfl⟩
lemma Has.weight {W : IV} (hw : W.Has y) (h : A.Has p x) : (AF.weight W A).Has p (y*x) := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact ⟨_,_,_,hw.mul ha,hw.mul hb,hw.mul hc,by ring⟩

lemma spread_bound {W : IV} (h : W.Has x) (hy : |y| ≤ 1) :
    |x*y| ≤ IV.rd (spread W) := by
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg x) hy)
  rw [abs_le]
  have hl := IV.rd_mono (le_max_left (-W.lo) W.hi)
  rw [IV.rd_neg] at hl
  exact ⟨le_trans (neg_le.mp hl) h.1, h.2.trans (IV.rd_mono (le_max_right _ _))⟩

lemma range_aux {a b c u v : ℝ} (ha : A.c.Has a) (hb : A.dx.Has b) (hc : A.dy.Has c)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    A.range.Has (a+b*u+c*v) := by
  have ⟨h1,h2⟩ := abs_le.mp (spread_bound hb hu)
  have ⟨h3,h4⟩ := abs_le.mp (spread_bound hc hv)
  simp only [IV.Has,range,sub_eq_add_neg,IV.rd_add,IV.rd_neg]
  constructor <;> linarith [ha.1,ha.2]

lemma Has.range (h : A.Has p x) : A.range.Has x := by
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  exact range_aux ha hb hc p.hu p.hv
lemma Has.mul (h : A.Has p x) (g : B.Has p y) : (A.mul B).Has p (x*y) := by
  have gy := g.range
  rcases h with ⟨a,b,c,ha,hb,hc,rfl⟩
  rcases g with ⟨d,e,f,hd,he,hf,rfl⟩
  exact ⟨_,_,_,ha.mul hd,(hb.mul gy).add (ha.mul he),(hc.mul gy).add (ha.mul hf),by ring⟩
lemma Has.sq (h : A.Has p x) : A.sq.Has p (x^2) := by rw [pow_two]; exact h.mul h

lemma secant {X Y : IV} {f d : ℝ → ℝ} (hx : X.Has x) (hy : X.Has y)
    (hd : ∀ z, X.Has z → HasDerivAt f (d z) z ∧ Y.Has (d z)) :
    ∃ m, Y.Has m ∧ f y - f x = m * (y-x) := by
  have forward {s t : ℝ} (hs : X.Has s) (ht : X.Has t) (hst : s < t) :
      ∃ m, Y.Has m ∧ f t - f s = m*(t-s) := by
    have hw (z : ℝ) (hz : z ∈ Icc s t) := hd z ⟨hs.1.trans hz.1,hz.2.trans ht.2⟩
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f d hst
      (fun z hz => (hw z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hw z (Ioo_subset_Icc_self hz)).1)
    exact ⟨d z,(hw z (Ioo_subset_Icc_self hz)).2,(eq_div_iff (sub_ne_zero.mpr hst.ne')).mp e |>.symm⟩
  rcases lt_trichotomy x y with h|h|h
  · exact forward hx hy h
  · exact ⟨_,(hd x hx).2,by rw [h]; ring⟩
  · obtain ⟨m,hm,he⟩ := forward hy hx h
    exact ⟨m,hm,by linarith⟩

lemma Has.lift {V Y : IV} {f d : ℝ → ℝ} (h : A.Has p x)
    (hv : ∀ z, A.c.Has z → V.Has (f z))
    (hd : ∀ z, A.range.Has z → HasDerivAt f (d z) z ∧ Y.Has (d z)) :
    (A.lift V Y).Has p (f x) := by
  have hx := h.range
  rcases h with ⟨a,b,c,ha,hb,hc,he⟩
  have ha' : A.range.Has a := by
    simpa using (range_aux (A:=A) ha hb hc (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1))
  obtain ⟨m,hm,eq⟩ := secant ha' hx hd
  exact ⟨_,_,_,hv _ ha,hm.mul hb,hm.mul hc,by rw [he] at eq ⊢; linarith only [eq]⟩
end AF
end Twelve
end

/-! ## FastRoot -/
section
/- Kernel-computable proposals for the fixed-point square root.
Every accepted value is certified by two integer inequalities.
A proposal can only affect evaluation time, never the interval endpoints. -/

namespace Twelve.IV

private theorem checkedSqrt_eq (n z : ℕ) : checkedSqrt n z = n.sqrt := by
  unfold checkedSqrt
  split
  · rename_i h
    split
    · rename_i h'
      exact le_antisymm (Nat.le_sqrt.mpr h) (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h'))
    · rfl
  · rename_i h
    split
    · rename_i h'
      have hu : n.sqrt < z := Nat.sqrt_lt.mpr (lt_of_not_ge h)
      exact le_antisymm (Nat.le_sqrt.mpr h') (by omega)
    · rfl

theorem fastRtN_eq (a : ℤ) : fastRtN a = rtN a := by
  simp only [fastRtN, checkedSqrt_eq, rtN]

theorem fastRoot_eq (A : IV) : A.fastRoot = A.root := by
  simp only [fastRoot, fastRtN_eq, root]

lemma Has.fastSqrt {A : IV} {x : ℝ} (h : A.Has x) : A.fastRoot.Has (Real.sqrt x) := by
  rw [fastRoot_eq]
  exact h.sqrt

end Twelve.IV
end

/-! ## AFInputs -/
section
/- Input boxes and the outer circle in affine coordinates. For a box with
odd width we round its midpoint down and its radius up by half a grid unit.
On the positive branch we use the difference of squares to compute the
secant slope, keeping the same two parameters as the input. -/

namespace Twelve.AF
open Real Ang

private lemma grid_ok (n : ℕ) : (IV.lit n).Has (pt n) := by
  simpa [IV.rd,IV.D,pt] using IV.lit_ok n

private lemma axis_ok {l h : ℕ} {x : ℝ} (hx : pt l ≤ x ∧ x ≤ pt h) :
    ∃ u : ℝ, |u| ≤ 1 ∧ x = pt (inputMid l h) + pt (inputRadius l h)*u := by
  have h₁ : pt h ≤ pt (inputMid l h) + pt (inputRadius l h) := by
    rw [← pt_plus]
    exact pt_mono (by unfold inputMid inputRadius; omega)
  have h₂ : pt (inputMid l h) ≤ pt l + pt (inputRadius l h) := by
    rw [← pt_plus]
    exact pt_mono (by unfold inputMid inputRadius; omega)
  rcases (pt_nonneg (inputRadius l h)).eq_or_lt with hr | hr
  · exact ⟨0,by norm_num,by linarith [hx.1,hx.2]⟩
  refine ⟨(x - pt (inputMid l h))/pt (inputRadius l h), abs_le.mpr ⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ hr]
    linarith [hx.1]
  · rw [div_le_iff₀ hr]
    linarith [hx.2]
  · rw [mul_div_cancel₀ _ hr.ne']
    ring

lemma box_ok {l h v w : ℕ} {x y : ℝ} (hx : pt l ≤ x ∧ x ≤ pt h)
    (hy : pt v ≤ y ∧ y ≤ pt w) :
    ∃ p : Param, (vx l h).Has p x ∧ (vy v w).Has p y := by
  obtain ⟨a,ha,ex⟩ := axis_ok hx
  obtain ⟨b,hb,ey⟩ := axis_ok hy
  refine ⟨⟨a,b,ha,hb⟩, ?_, ?_⟩
  · exact ⟨_,_,_,grid_ok (inputMid l h), grid_ok (inputRadius l h), IV.zero, by simpa using ex⟩
  · exact ⟨_,_,_,grid_ok (inputMid v w), IV.zero, grid_ok (inputRadius v w), by simpa using ey⟩

private lemma curveHalf_ok : curveHalf.Has (1/2) := by
  rw [← pt_mid]
  exact grid_ok mid

private lemma curveHeight_ok {I : IV} {t : ℝ} (h : I.Has t) :
    (curveHeight I).Has (√(5-(t+1/2)^2)) := by
  have h5 : (IV.num 5).Has 5 := by simpa using IV.num_ok 5
  exact (h5.sub (h.add curveHalf_ok).sq).fastSqrt

private lemma curveHeight_lo (I : IV) : 0 ≤ (curveHeight I).lo := by
  rw [curveHeight, IV.fastRoot_eq]
  exact Int.natCast_nonneg _

private lemma curve_secant {y a : ℝ} (hy : 0 < √(5-(y+1/2)^2))
    (ha : 0 < √(5-(a+1/2)^2)) :
    √(5-(y+1/2)^2) - √(5-(a+1/2)^2) =
      (-(y+1/2+(a+1/2))/(√(5-(y+1/2)^2) + √(5-(a+1/2)^2)))*(y-a) := by
  rw [div_mul_eq_mul_div, eq_div_iff (add_pos hy ha).ne']
  linear_combination Real.sq_sqrt (Real.sqrt_pos.mp hy).le - Real.sq_sqrt (Real.sqrt_pos.mp ha).le

lemma Has.curve {Y : AF} {p : Param} {y : ℝ} (hy : Y.Has p y) :
    (curve Y).Has p (√(5-(y+1/2)^2)-1/2) := by
  have hR := hy.range
  have hH := curveHeight_ok hR
  unfold AF.curve
  dsimp only
  split
  · rename_i hpos
    rcases hy with ⟨a,b,c,ha,hb,hc,he⟩
    have ha' : Y.range.Has a := by
      simpa using (range_aux (A := Y) ha hb hc (by norm_num : |(0:ℝ)| ≤ 1)
        (by norm_num : |(0:ℝ)| ≤ 1))
    have hC := curveHeight_ok ha
    have eq := curve_secant (hH.pos hpos) ((curveHeight_ok ha').pos hpos)
    have hden : 0 < ((curveHeight Y.range).plus (curveHeight Y.c)).lo :=
      add_pos_of_pos_of_nonneg hpos (curveHeight_lo _)
    have hm := ((hR.add curveHalf_ok).add (ha.add curveHalf_ok)).neg.div (hH.add hC) hden
    refine ⟨_,_,_,hC.sub curveHalf_ok,hm.mul hb,hm.mul hc,?_⟩
    rw [he] at eq ⊢
    linarith only [eq]
  · exact const_ok (hH.sub curveHalf_ok)

end Twelve.AF
end

/-! ## GlobalCornerBase -/
section
/- Exact integer tests decide whether all points lie inside a circle,
outside it, or beyond a horizontal or vertical tangent. Ambiguous tests
keep both affine enclosures. The two signed kernels use the same tests. -/
namespace Twelve.AF
open Real Ang

variable {X Y : AF} {p : Param} {x y : ℝ} {r : ℕ}

/- Integer lower bound for the absolute value, in fixed-point units. -/

lemma nearAbs_ok {A : IV} (h : A.Has x) : IV.rd (nearAbs A) ≤ |x| := by
  unfold nearAbs
  rcases le_total 0 (max A.lo (-A.hi)) with hl|hl
  · rw [max_eq_right hl]
    rcases le_total A.lo (-A.hi) with he|he
    · rw [max_eq_right he, IV.rd_neg]
      exact (neg_le_neg h.2).trans (neg_le_abs _)
    · rw [max_eq_left he]
      exact h.1.trans (le_abs_self _)
  · rw [max_eq_left hl, IV.rd_zero]
    exact abs_nonneg _

lemma nearAbs_nonneg (A : IV) : 0 ≤ IV.rd (nearAbs A) := by
  rw [← IV.rd_zero]
  exact IV.rd_mono (le_max_left _ _)

lemma farAbs_ok {A : IV} (h : A.Has x) : |x| ≤ IV.rd (spread A) := by
  simpa using spread_bound h (show |(1:ℝ)| ≤ 1 by norm_num)

lemma rd_pt (r : ℕ) : IV.rd r = pt r := by simp [IV.rd, pt, IV.D]

lemma inside_ok (hx : X.Has p x) (hy : Y.Has p y)
    (h : spread X.range ^ 2 + spread Y.range ^ 2 ≤ (r:ℤ) ^ 2) :
    x ^ 2 + y ^ 2 ≤ pt r ^ 2 := by
  have h' : IV.rd (spread X.range) ^ 2 + IV.rd (spread Y.range) ^ 2 ≤ IV.rd r ^ 2 := by
    have g : ((spread X.range : ℤ):ℝ) ^ 2 + ((spread Y.range : ℤ):ℝ) ^ 2 ≤
        ((r:ℤ):ℝ) ^ 2 := by exact_mod_cast h
    have hp := IV.Dreal
    unfold IV.rd
    field_simp
    linarith only [g]
  rw [rd_pt] at h'
  rw [← sq_abs x, ← sq_abs y]
  exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (farAbs_ok hx.range) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (farAbs_ok hy.range) 2)).trans h'

lemma outside_ok (hx : X.Has p x) (hy : Y.Has p y)
    (h : (r:ℤ) ^ 2 < nearAbs X.range ^ 2 + nearAbs Y.range ^ 2) :
    pt r ^ 2 < x ^ 2 + y ^ 2 := by
  have h' : IV.rd r ^ 2 < IV.rd (nearAbs X.range) ^ 2 + IV.rd (nearAbs Y.range) ^ 2 := by
    have g : ((r:ℤ):ℝ) ^ 2 <
        ((nearAbs X.range : ℤ):ℝ) ^ 2 + ((nearAbs Y.range : ℤ):ℝ) ^ 2 := by exact_mod_cast h
    have hp := IV.Dreal
    unfold IV.rd
    field_simp
    linarith only [g]
  rw [rd_pt] at h'
  rw [← sq_abs x, ← sq_abs y]
  exact h'.trans_le (add_le_add
    (pow_le_pow_left₀ (nearAbs_nonneg _) (nearAbs_ok hx.range) 2)
    (pow_le_pow_left₀ (nearAbs_nonneg _) (nearAbs_ok hy.range) 2))

/- Apply a first-quadrant formula to one coordinate of an odd function. -/

lemma Has.bySign (hx : X.Has p x) {f : AF → AF} {g : ℝ → ℝ}
    (hodd : g (-x) = -g x)
    (hf : ∀ {U : AF} {u : ℝ}, U.Has p u → 0 ≤ u → u ^ 2 = x ^ 2 → (f U).Has p (g u)) :
    (X.bySign f).Has p (g x) := by
  have pos (h : 0 ≤ x) := hf hx h rfl
  have neg (h : x ≤ 0) : (f X.neg).neg.Has p (g x) := by
    have t := (hf hx.neg (neg_nonneg.mpr h) (neg_sq _)).neg
    rwa [hodd, neg_neg] at t
  unfold AF.bySign
  split
  · next h => exact pos ((IV.rd_zero.symm.le.trans (IV.rd_mono h)).trans hx.range.1)
  split
  · next h => exact neg (hx.range.2.trans ((IV.rd_mono h).trans IV.rd_zero.le))
  rcases le_total 0 x with h|h
  · exact (pos h).left _
  · exact Has.right _ (neg h)

lemma Has.curved (hx : X.Has p x) (hy : Y.Has p y)
    {C : AF} {c : ℝ} {f : AF → AF} {g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hc : C.Has p c)
    (hf : ∀ {U : AF} {u : ℝ}, U.Has p u → (f U).Has p (g u))
    (hout : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → pt r ^ 2 < a ^ 2 + b ^ 2 →
      signedK k a b = g a + g b - c)
    (h : pt r ^ 2 < x ^ 2 + y ^ 2) :
    (AF.curved X Y C f).Has p (signedK k x y) := by
  unfold AF.curved
  apply hx.bySign (g := fun a => signedK k a y) (Inner.signed_left_neg k x y)
  intro U u hu hpu hsu
  apply hy.bySign (g := fun b => signedK k u b) (Inner.signed_right_neg k u y)
  intro V v hv hpv hsv
  rw [hout u v hpu hpv (by rwa [hsu, hsv])]
  exact ((hf hu).add (hf hv)).sub hc

/- A tangent test is cheaper than evaluating two inverse trigonometric functions. -/

lemma Has.corner (hx : X.Has p x) (hy : Y.Has p y)
    {flat C : AF} {c : ℝ} {f : AF → AF} {g : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hc : C.Has p c)
    (hf : ∀ {U : AF} {u : ℝ}, U.Has p u → (f U).Has p (g u))
    (hflat : x ^ 2 + y ^ 2 ≤ pt r ^ 2 → flat.Has p (signedK k x y))
    (hout : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → pt r ^ 2 < a ^ 2 + b ^ 2 →
      signedK k a b = g a + g b - c)
    (hside : ∀ a b : ℝ, pt r ≤ a → signedK k a b = g b)
    (htop : ∀ a b : ℝ, pt r ≤ b → signedK k a b = g a) :
    (AF.corner X Y r flat C f).Has p (signedK k x y) := by
  have edge {U : AF} {u : ℝ} (hu : U.Has p u) (h : (r:ℤ) ≤ U.range.lo) :
      pt r ≤ u := by rw [← rd_pt]; exact (IV.rd_mono h).trans hu.range.1
  have back {U : AF} {u : ℝ} (hu : U.Has p u) (h : U.range.hi ≤ -(r:ℤ)) :
      pt r ≤ -u := by
    have hb := hu.range.2.trans (IV.rd_mono h)
    rw [IV.rd_neg, rd_pt] at hb
    linarith only [hb]
  have outer := hx.curved hy hc hf hout
  unfold AF.corner
  split
  · next h => rw [hside x y (edge hx h)]; exact hf hy
  split
  · next h => rw [htop x y (edge hy h)]; exact hf hx
  split
  · next h =>
      have ht := hside (-x) y (back hx h)
      rw [Inner.signed_left_neg] at ht
      have h' := (hf hy).neg
      rwa [← ht, neg_neg] at h'
  split
  · next h =>
      have ht := htop x (-y) (back hy h)
      rw [Inner.signed_right_neg] at ht
      have h' := (hf hx).neg
      rwa [← ht, neg_neg] at h'
  split
  · next h => exact hflat (inside_ok hx hy h)
  split
  · next h => exact outer (outside_ok hx hy h)
  rcases le_or_gt (x ^ 2 + y ^ 2) (pt r ^ 2) with h|h
  · exact (hflat h).left _
  · exact Has.right _ (outer h)

end Twelve.AF
end

/-! ## PrimSecant -/
section
/- A secant estimate for the circular segment primitive, valid even if
the interval crosses a point of tangency. -/
namespace Twelve
open Real Set
noncomputable section

namespace PrimSecant

variable {r b x y : ℝ}

lemma left_flat (hr : 0 < r) (hx : x ≤ -r) :
    primitive x r = (r^2 * (-(π/2))) / 2 := by
  have h : x / r ≤ -1 := (div_le_iff₀ hr).mpr (by linarith)
  rw [primitive, arcsin_of_le_neg_one h,
    Real.sqrt_eq_zero_of_nonpos (show r^2-x^2 ≤ 0 by nlinarith), mul_zero, add_zero]

lemma right_flat (hr : 0 < r) (hx : r ≤ x) :
    primitive x r = (r^2 * (π/2)) / 2 := by
  rw [primitive, arcsin_of_one_le ((one_le_div hr).mpr hx),
    Real.sqrt_eq_zero_of_nonpos (show r^2-x^2 ≤ 0 by nlinarith), mul_zero, add_zero]

lemma clipped_left (hr : 0 < r) (x : ℝ) :
    primitive x r = primitive (max x (-r)) r := by
  rcases le_total x (-r) with hx|hx
  · rw [max_eq_right hx, left_flat hr hx, left_flat hr le_rfl]
  · rw [max_eq_left hx]

lemma clipped_right (hr : 0 < r) (y : ℝ) :
    primitive y r = primitive (min y r) r := by
  rcases le_total y r with hy|hy
  · rw [min_eq_left hy]
  · rw [min_eq_right hy, right_flat hr hy, right_flat hr le_rfl]

/- Only interior derivatives are needed, even at the two tangencies. -/
lemma segment {l u : ℝ} (hr : 0 < r) (hl : -r ≤ l) (hu : u ≤ r) (h : l < u) :
    ∃ c ∈ Ioo l u, primitive u r - primitive l r = √(r^2-c^2) * (u-l) := by
  have hc : Continuous (fun z => primitive z r) := by
    unfold primitive
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo l u) :
      HasDerivAt (fun z => primitive z r) (√(r^2-t^2)) t := by
    have hb := mul_pos (sub_pos.mpr (ht.2.trans_le hu)) (sub_pos.mpr (hl.trans_lt ht.1))
    exact Inner.primitive_deriv hr (by linarith only [hb])
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (fun z => primitive z r)
    (fun t => √(r^2-t^2)) h hc.continuousOn hd
  exact ⟨c,hc',((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

lemma ordered_bounds (hr : 0 < r) (hb : 0 ≤ b) (hxy : x ≤ y)
    (hu : ∀ t, x ≤ t → t ≤ y → √(r^2-t^2) ≤ b) :
    0 ≤ primitive y r - primitive x r ∧ primitive y r - primitive x r ≤ b*(y-x) := by
  have hpos := mul_nonneg hb (sub_nonneg.mpr hxy)
  rcases le_or_gt y (-r) with hy|hy
  · rw [left_flat hr hy, left_flat hr (hxy.trans hy), sub_self]
    exact ⟨le_rfl,hpos⟩
  rcases le_or_gt r x with hx|hx
  · rw [right_flat hr (hx.trans hxy), right_flat hr hx, sub_self]
    exact ⟨le_rfl,hpos⟩
  let l := max x (-r)
  let u := min y r
  have hxl : x ≤ l := le_max_left _ _
  have huy : u ≤ y := min_le_left _ _
  have hlu : l ≤ u :=
    max_le (le_min hxy hx.le) (le_min hy.le (by linarith))
  have hx' : primitive x r = primitive l r := clipped_left hr x
  have hy' : primitive y r = primitive u r := clipped_right hr y
  rw [hx', hy']
  rcases hlu.eq_or_lt with e|hlt
  · rw [e, sub_self]
    exact ⟨le_rfl,hpos⟩
  obtain ⟨c,hc,he⟩ := segment hr (le_max_right _ _) (min_le_right _ _) hlt
  have hbound := hu c (hxl.trans hc.1.le) (hc.2.le.trans huy)
  rw [he]
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hlu),
    mul_le_mul hbound (sub_le_sub huy hxl) (sub_nonneg.mpr hlu) hb⟩

lemma ordered (hr : 0 < r) (hb : 0 ≤ b) (hxy : x ≤ y)
    (hu : ∀ t, x ≤ t → t ≤ y → √(r^2-t^2) ≤ b) :
    ∃ m, 0 ≤ m ∧ m ≤ b ∧ primitive y r - primitive x r = m*(y-x) := by
  rcases hxy.eq_or_lt with e|hlt
  · exact ⟨0,le_rfl,hb,by rw [e,sub_self,zero_mul]⟩
  have hp := sub_pos.mpr hlt
  obtain ⟨hn,hm⟩ := ordered_bounds hr hb hxy hu
  exact ⟨(primitive y r - primitive x r)/(y-x), div_nonneg hn hp.le,
    (div_le_iff₀ hp).mpr hm, (div_mul_cancel₀ _ hp.ne').symm⟩

end PrimSecant

/- A nonnegative secant slope bounded by any bound on the half-chord
length along the segment. Either endpoint order is allowed. -/
theorem prim_lipschitz {r b x y : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hu : ∀ t, min x y ≤ t → t ≤ max x y → Real.sqrt (r^2-t^2) ≤ b) :
    ∃ m, 0 ≤ m ∧ m ≤ b ∧ primitive y r - primitive x r = m*(y-x) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_right h] at hu
    exact PrimSecant.ordered hr hb h hu
  · rw [min_eq_right h, max_eq_left h] at hu
    obtain ⟨m,hm,hm',e⟩ := PrimSecant.ordered hr hb h hu
    exact ⟨m,hm,hm',by linarith only [e]⟩

/- Both bounds can be transmitted to the secant, without first testing
whether the interval meets a tangent. A positive lower bound automatically
places both endpoints strictly inside the circle's horizontal span. -/
theorem prim_secant {r a b x y : ℝ} (hr : 0 < r)
    (hu : ∀ t, min x y ≤ t → t ≤ max x y →
      a ≤ Real.sqrt (r^2-t^2) ∧ Real.sqrt (r^2-t^2) ≤ b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ primitive y r - primitive x r = m*(y-x) := by
  have hx := hu x (min_le_left _ _) (le_max_left _ _)
  have hy := hu y (min_le_right _ _) (le_max_right _ _)
  have hb : 0 ≤ b := (Real.sqrt_nonneg _).trans hx.2
  rcases le_or_gt a 0 with ha|ha
  · obtain ⟨m,hm,hm',e⟩ := prim_lipschitz (x := x) (y := y) hr hb
      (fun t l u => (hu t l u).2)
    exact ⟨m,ha.trans hm,hm',e⟩
  have interior (z : ℝ) (hz : a ≤ √(r^2-z^2)) : -r < z ∧ z < r := by
    have hsq := Real.sqrt_pos.mp (ha.trans_le hz)
    exact abs_lt.mp (abs_lt_of_sq_lt_sq (sub_pos.mp hsq) hr.le)
  have ix := interior x hx.1
  have iy := interior y hy.1
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,e⟩ := PrimSecant.segment hr ix.1.le iy.2.le h
    have h' := hu c ((min_le_left _ _).trans hc.1.le) (hc.2.le.trans (le_max_right _ _))
    exact ⟨_,h'.1,h'.2,e⟩
  · exact ⟨_,hx.1,hx.2,by rw [h]; ring⟩
  · obtain ⟨c,hc,e⟩ := PrimSecant.segment hr iy.1.le ix.2.le h
    have h' := hu c ((min_le_right _ _).trans hc.1.le) (hc.2.le.trans (le_max_left _ _))
    exact ⟨_,h'.1,h'.2,by linarith only [e]⟩

end
end Twelve
end

/-! ## TrigIV -/
section
namespace Twelve.IV
open Real Ang
variable {A B : IV} {x y : ℝ}

lemma rawTheta_sound (n r : ℕ) (hr : 0 < r) :
    (rawTheta n r).Has (arcsin ((n:ℝ)/r)/(π/2)) := by
  have p : (0:ℤ) < 2^46 := by norm_num
  have hd := Dreal
  have h (up : Bool) := estimate_correct (m:=base) (by norm_num [base]) hr 46 n up
  have hpi := pi_div_two_pos
  constructor
  · let z : ℤ := (estimate base 46 n r false:ℤ) * D
    have q := Int.ediv_mul_le z p.ne'
    have q' : ((z / 2^46:ℤ):ℝ) * 2^46 ≤ (estimate base 46 n r false:ℝ) * D := by
      unfold z at *
      exact_mod_cast q
    have g := h false
    simp only [Dir, Bool.false_eq_true,if_false] at g
    change ((z / 2^46:ℤ):ℝ) / D ≤ _
    rw [div_le_div_iff₀ hd hpi]
    nlinarith only [mul_le_mul_of_nonneg_right q' hpi.le, mul_le_mul_of_nonneg_right g hd.le]
  · let z : ℤ := (estimate base 46 n r true:ℤ) * D
    have q := Int.lt_ediv_add_one_mul_self z p
    have q' : (estimate base 46 n r true:ℝ) * D ≤ (((z / 2^46:ℤ):ℝ)+1) * 2^46 := by
      unfold z at *
      exact_mod_cast q.le
    have g := h true
    simp only [Dir,if_true] at g
    change _ ≤ ((z / 2^46+1:ℤ):ℝ) / D
    rw [div_le_div_iff₀ hpi hd,Int.cast_add,Int.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_right q' hpi.le, mul_le_mul_of_nonneg_right g hd.le]

lemma angle1_sound (n : ℤ) {r : ℕ} (hr : 0 < r) :
    (angle1 n r).Has (arcsin (rd n / pt r)/(π/2)) := by
  rw [rd,pt,show (Ang.scale:ℝ) = D by simp [D],div_div_div_cancel_right₀ Dreal.ne']
  unfold angle1
  split
  · next hn =>
    have g := (rawTheta_sound (-n).toNat r hr).neg
    rw [show ((-n).toNat:ℝ) = -(n:ℝ) by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hn.le),
      neg_div,arcsin_neg,neg_div,neg_neg] at g
    exact g
  · next hn =>
    have g := rawTheta_sound n.toNat r hr
    rw [show (n.toNat:ℝ) = (n:ℝ) by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hn)] at g
    exact g

lemma Has.angle (h : A.Has x) {r : ℕ} (hr : 0 < r) (hp : halfπ.Has (π/2)) :
    (A.angle r).Has (arcsin (x / pt r)) := by
  have g : (IV.mk (angle1 A.lo r).lo (angle1 A.hi r).hi).Has (arcsin (x / pt r) / (π/2)) := by
    exact ⟨(angle1_sound A.lo hr).1.trans
      (div_le_div_of_nonneg_right (arcsin_le_arcsin (div_le_div_of_nonneg_right h.1
        (pt_nonneg _))) pi_div_two_pos.le),
      (div_le_div_of_nonneg_right (arcsin_le_arcsin (div_le_div_of_nonneg_right h.2
        (pt_nonneg _))) pi_div_two_pos.le).trans (angle1_sound A.hi hr).2⟩
  simpa only [div_mul_cancel₀ _ pi_div_two_pos.ne'] using g.mul hp
end Twelve.IV
end

/-! ## PiIV -/
section
namespace Twelve.IV
open Real

theorem halfπ_ok : halfπ.Has (π/2) := by
  norm_num [halfπ, Has, rd, D, Ang.scale]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

end Twelve.IV
end

/-! ## LinTrig -/
section
namespace Twelve.AF
open Real Ang
variable {p : Param} {X : AF} {x : ℝ} {r : ℕ}

lemma rad_ok (r : ℕ) : (IV.lit (r:ℤ)).Has (pt r) := by
  simpa only [IV.rd, IV.D, Int.cast_natCast, pt] using (IV.lit_ok (r:ℤ))

lemma radic_ok {A : IV} (hx : A.Has x) (r : ℕ) : (radic A r).Has (pt r ^ 2 - x ^ 2) :=
  (rad_ok r).sq.sub hx.sq

lemma valPrim_ok {A : IV} (hx : A.Has x) (hr : 0 < r) :
    (valPrim A r).Has (primitive x (pt r)) := by
  have h : (IV.lit 5000000000000000).Has (1/2) := by
    norm_num [IV.Has, IV.lit, IV.rd, IV.D, scale]
  unfold primitive
  rw [← mul_one_div]
  exact (((rad_ok r).sq.mul (hx.angle hr IV.halfπ_ok)).add
    (hx.mul (radic_ok hx r).fastSqrt)).mul h

lemma Has.asinA (h : X.Has p x) (hr : 0 < r) :
    (X.asinA r).Has p (arcsin (x / pt r)) := by
  unfold AF.asinA
  dsimp only
  split
  · next hv =>
    apply h.lift (f:=fun z => arcsin (z / pt r)) (d:=fun z => 1 / √(pt r ^ 2 - z ^ 2))
    · exact fun _ hz => hz.angle hr IV.halfπ_ok
    · intro z hz
      have he := radic_ok hz r
      exact ⟨Inner.asin_deriv (pt_pos hr) (sub_pos.mp (he.pos hv.1)),
        by simpa only [one_div] using he.fastSqrt.inv hv.2⟩
  · exact const_ok (h.range.angle hr IV.halfπ_ok)

lemma Has.primA (h : X.Has p x) (hr : 0 < r) :
    (X.primA r).Has p (primitive x (pt r)) := by
  have hx := h.range
  rcases h with ⟨a,b,c,ha,hb,hc,he⟩
  have ha' : X.range.Has a := by
    simpa using (range_aux (A:=X) ha hb hc (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1))
  let B := (radic X.range r).fastRoot
  have ht : ∀ t, min a x ≤ t → t ≤ max a x → B.Has √(pt r ^ 2 - t ^ 2) :=
    fun _ hlo hhi => (radic_ok (A:=X.range)
      ⟨(le_min ha'.1 hx.1).trans hlo, hhi.trans (max_le ha'.2 hx.2)⟩ r).fastSqrt
  obtain ⟨m,h1,h2,eq⟩ := prim_secant (pt_pos hr) (a:=IV.rd B.lo) (b:=IV.rd B.hi) ht
  have hm : B.Has m := ⟨h1,h2⟩
  exact ⟨_,_,_,valPrim_ok ha hr,hm.mul hb,hm.mul hc,by rw [he] at eq ⊢; linarith only [eq]⟩

end Twelve.AF
end

/-! ## GlobalCorner -/
section
/- Affine enclosures of the signed arc and signed disk primitives. -/
namespace Twelve.AF
open Real Ang

variable {X Y : AF} {p : Param} {x y : ℝ} {r : ℕ}

lemma quadrantArea_ok (r : ℕ) : (quadrantArea r).Has (pt r ^ 2 * π / 4) := by
  have hhalf : (IV.lit 5000000000000000).Has (1/2) := by
    norm_num [IV.lit, IV.Has, IV.rd, IV.D, scale]
  have hrad : (IV.lit r).Has (pt r) := by rw [← rd_pt]; exact IV.lit_ok _
  rw [show pt r ^ 2 * π / 4 = pt r ^ 2 * (π/2) * (1/2) by ring]
  exact (hrad.sq.mul IV.halfπ_ok).mul hhalf

lemma Has.arcK (hx : X.Has p x) (hy : Y.Has p y) (hr : 0 < r) :
    (AF.arcK X Y r).Has p (signedK (cap (pt r)) x y) := by
  have hp := pt_pos hr
  unfold AF.arcK
  refine hx.corner hy (g := fun z => arcsin (z / pt r)) (const_ok IV.halfπ_ok)
    (fun h => h.asinA hr) ?_ ?_ ?_ ?_
  · intro h
    rw [Inner.cap_inside hp h]
    exact const_ok IV.zero
  · intro a b ha hb h
    rw [signed_pos hp ha hb, cap, max_eq_left ((cap_switch ha hb hp).1 h.le),
      width_pos_arg hp ha, width_pos_arg hp hb]
  · exact fun _ b ha => Inner.cap_right hp ha b
  · exact fun a _ hb => Inner.cap_top hp hb a

lemma Has.areaK (hx : X.Has p x) (hy : Y.Has p y) (hr : 0 < r) :
    (AF.areaK X Y r).Has p (signedK (diskK (pt r)) x y) := by
  have hp := pt_pos hr
  unfold AF.areaK
  refine hx.corner hy (g := fun z => primitive z (pt r)) (const_ok (quadrantArea_ok r))
    (fun h => h.primA hr) ?_ ?_ ?_ ?_
  · intro h
    rw [Inner.disk_inside hp h]
    exact hx.mul hy
  · intro a b ha hb h
    rw [Inner.disk_signed_pos hp ha hb, diskK, if_pos ⟨ha,hb⟩, if_neg h.not_ge]
    ring
  · exact fun _ b ha => Inner.disk_right hp ha b
  · exact fun a _ hb => Inner.disk_top hp hb a

end Twelve.AF
end

/-! ## GlobalScore -/
section
/- Apply the two-dimensional finite difference to the corner enclosures,
then take exactly the weighted combination that defines the second charge. -/
namespace Twelve.AF
open Real Ang

variable {X Y : AF} {p : Param} {x y : ℝ}

lemma halfUnit_ok : halfUnit.Has p (1/2) := by
  apply const_ok
  norm_num [IV.Has, IV.lit, IV.rd, IV.D, scale]

lemma Has.fourAF (hx : X.Has p x) (hy : Y.Has p y)
    {K : AF → AF → AF} {k : ℝ → ℝ → ℝ}
    (hk : ∀ {U V : AF} {u v : ℝ}, U.Has p u → V.Has p v → (K U V).Has p (k u v)) :
    (AF.fourAF K X Y).Has p (diff4 k x y) := by
  have ha := hx.add halfUnit_ok
  have hb := hx.sub halfUnit_ok
  have hc := hy.add halfUnit_ok
  have hd := hy.sub halfUnit_ok
  exact (((hk ha hc).add (hk hb hd)).sub (hk hb hc)).sub (hk ha hd)

lemma centi_pt (n : ℕ) : pt (centi n) = (n:ℝ)/100 := by
  norm_num [pt, centi, scale]
  ring

lemma Has.arcSample (hx : X.Has p x) (hy : Y.Has p y) (n : ℕ) (hn : 0 < n) :
    (AF.arcSample X Y n).Has p (angular (xy x y) ((n:ℝ)/100)) := by
  have hp : 0 < centi n := Nat.mul_pos hn (by decide)
  rw [← centi_pt, angular_formula _ (pt_pos hp)]
  exact hx.fourAF hy (K := fun U V => AF.arcK U V (centi n))
    (k := signedK (cap (pt (centi n)))) (fun hu hv => hu.arcK hv hp)

lemma Has.diskSample (hx : X.Has p x) (hy : Y.Has p y) (n : ℕ) (hn : 0 < n) :
    (AF.diskSample X Y n).Has p (disk (xy x y) ((n:ℝ)/100)) := by
  have hp : 0 < centi n := Nat.mul_pos hn (by decide)
  rw [← centi_pt, disk_formula (pt_pos hp).le]
  exact hx.fourAF hy (K := fun U V => AF.areaK U V (centi n))
    (k := signedK (diskK (pt (centi n)))) (fun hu hv => hu.areaK hv hp)

lemma coeffB_ok (n : ℤ) : (coeffB n).Has ((n:ℝ)/10000000000) := by
  rw [show (n:ℝ)/10000000000 = IV.rd (n * 1000000) by
    norm_num [IV.rd, IV.D, scale]; ring]
  exact IV.lit_ok _

lemma weight57_ok : weight57.Has wt57 := by
  norm_num [weight57, IV.Has, IV.rd, IV.D, scale]
  constructor <;> linarith only [wt57_box.1, wt57_box.2]

lemma weight127_ok : weight127.Has wt127 := by
  norm_num [weight127, IV.Has, IV.rd, IV.D, scale]
  constructor <;> linarith only [wt127_box.1, wt127_box.2]

set_option maxHeartbeats 1400000 in
lemma Has.scoreAF (hx : X.Has p x) (hy : Y.Has p y) :
    (AF.scoreAF X Y).Has p (priceB.score (xy x y)) := by
  rw [Inner.score_eq]
  have h57 := Has.weight weight57_ok (hx.arcSample hy 57 (by decide))
  have h58 := Has.weight (coeffB_ok 361436280) (hx.arcSample hy 58 (by decide))
  have h70 := Has.weight (coeffB_ok 163219433) (hx.arcSample hy 70 (by decide))
  have h124 := Has.weight (coeffB_ok 1244173606) (hx.arcSample hy 124 (by decide))
  have h125 := Has.weight (coeffB_ok 66099880) (hx.arcSample hy 125 (by decide))
  have h127 := Has.weight weight127_ok (hx.arcSample hy 127 (by decide))
  have h128 := Has.weight (coeffB_ok 269370551) (hx.arcSample hy 128 (by decide))
  have h132 := Has.weight (coeffB_ok 349325112) (hx.arcSample hy 132 (by decide))
  have h18 := Has.weight (coeffB_ok 3738938098) (hx.diskSample hy 18 (by decide))
  have h95 := Has.weight (coeffB_ok 76935855) (hx.diskSample hy 95 (by decide))
  have h97 := Has.weight (coeffB_ok 191269751) (hx.diskSample hy 97 (by decide))
  have h98 := Has.weight (coeffB_ok (-239953142)) (hx.diskSample hy 98 (by decide))
  have h99 := Has.weight (coeffB_ok 32624977) (hx.diskSample hy 99 (by decide))
  have h105 := Has.weight (coeffB_ok (-265679889)) (hx.diskSample hy 105 (by decide))
  have h110 := Has.weight (coeffB_ok 300520443) (hx.diskSample hy 110 (by decide))
  have h112 := Has.weight (coeffB_ok (-144343689)) (hx.diskSample hy 112 (by decide))
  have h113 := Has.weight (coeffB_ok (-8279523065)) (hx.diskSample hy 113 (by decide))
  have h114 := Has.weight (coeffB_ok 13368422375) (hx.diskSample hy 114 (by decide))
  simpa only [Int.cast_ofNat, Int.cast_neg, Nat.cast_ofNat] using
    ((((h57.add h58).add (h70.add h124)).add ((h125.add h127).add (h128.add (h132.add h18)))).add (((h95.add h97).add (h98.add h99)).add ((h105.add h110).add (h112.add (h113.add h114)))))

end Twelve.AF
end

/-! ## ScoreLimit -/
section
namespace Twelve.AF
open Ang

def p0 : Param := ⟨0,0,by norm_num,by norm_num⟩
lemma centerT_ok : centerT.Has p0 (3/2) := by
  apply const_ok
  norm_num [IV.Has, IV.lit, IV.rd, IV.D, scale]

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

private theorem checkP : (scoreAF halfUnit halfUnit).range.hi ≤ targetP := by decide +kernel
private theorem checkT : (scoreAF centerT halfUnit).range.hi ≤ targetT := by decide +kernel

lemma priceP_le : priceB.score P ≤ IV.rd targetP :=
  (Has.scoreAF (halfUnit_ok (p:=p0)) halfUnit_ok).range.2.trans (IV.rd_mono checkP)

lemma priceT_le : priceB.score T ≤ IV.rd targetT :=
  (Has.scoreAF centerT_ok halfUnit_ok).range.2.trans (IV.rd_mono checkT)

variable {p : Param} {X Y : AF} {x y : ℝ}

lemma Has.aboveP (hx : X.Has p x) (hy : Y.Has p y) (ok : AF.aboveP X Y = true) :
    priceB.score P < priceB.score (xy x y) :=
  priceP_le.trans_lt ((IV.rd_lt (of_decide_eq_true ok)).trans_le (hx.scoreAF hy).range.1)

lemma Has.aboveT (hx : X.Has p x) (hy : Y.Has p y) (ok : AF.aboveT X Y = true) :
    priceB.score T < priceB.score (xy x y) :=
  priceT_le.trans_lt ((IV.rd_lt (of_decide_eq_true ok)).trans_le (hx.scoreAF hy).range.1)
end Twelve.AF
end

/-! ## CheckCore -/
section
namespace Twelve.Ang
open AF

lemma outsideOne {x y : ℝ} {l v : ℕ} (hl : pt l ≤ x) (hv : pt v ≤ y)
    (h : scale*scale < l*l+v*v) : 1 < x^2+y^2 := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have e : (scale:ℝ)*scale < (l:ℝ)*l+(v:ℝ)*v := by exact_mod_cast h
  apply lt_of_lt_of_le _ (add_le_add
    (pow_le_pow_left₀ (pt_nonneg _) hl 2) (pow_le_pow_left₀ (pt_nonneg _) hv 2))
  unfold pt
  field_simp
  linarith only [e]

lemma central_close {x : ℝ} {l u : ℕ} (hl : pt l ≤ x) (hu : x ≤ pt u)
    (a : 495*10^13 ≤ l) (b : u ≤ 505*10^13) : |x-1/2| ≤ 1/200 := by
  have h1 := (pt_mono a).trans hl
  have h2 := hu.trans (pt_mono b)
  norm_num [pt,scale] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

theorem nodeC_sound (B : Box) (ok : nodeC B = true) : Covers CoreTest B := by
  intro x y _ hm
  rcases hm with ⟨hl,hu,hv,hw⟩
  obtain ⟨p,hx,hy⟩ := box_ok ⟨hl,hu⟩ ⟨hv,hw⟩
  unfold nodeC at ok
  split at ok
  · next h =>
    have hxy := innerLocal x y (central_close hl hu h.1 h.2.1)
      (central_close hv hw h.2.2.1 h.2.2.2)
    exact ⟨fun _ => hxy,fun _ _ => gap.trans_le hxy.1⟩
  split at ok
  · next he =>
    refine ⟨fun h => False.elim ((outsideOne hl hv he).not_ge h),fun _ h => ?_⟩
    split at ok
    · next hx' =>
      have e := (pt_mono hx').trans hl
      norm_num [pt,unit,scale] at e
      linarith only [e,h]
    · exact hx.aboveT hy ok
  · have h := hx.aboveP hy ok
    exact ⟨fun _ => ⟨h.le,fun eq => (h.ne' eq).elim⟩,fun _ _ => gap.trans h⟩

theorem core_of_cover (h : Covers CoreTest root) : ∀ x y, zone x y → CoreTest x y :=
  fun x y hz => h x y hz (root_mem hz)
end Twelve.Ang

namespace Twelve.Ang

theorem checked_sound {p : ℝ → ℝ → Prop} {f : Box → Bool}
    (test : ∀ B, f B = true → Covers p B) {B : Box} (ht : Checked f B) : Covers p B := by
  induction ht with
  | leaf h =>
      rw [Bool.or_eq_true] at h
      exact h.elim (fun e _ _ hz hm => (outside_sound hz hm e).elim) (test _)
  | branch _ _ hl hr => exact glue hl hr
  | cutX m _ _ hl hr =>
    intro x y hz hm
    rcases le_total x (pt m) with h|h
    · exact hl x y hz ⟨hm.1,h,hm.2.2⟩
    · exact hr x y hz ⟨h,hm.2.1,hm.2.2⟩
  | cutY m _ _ hl hr =>
    intro x y hz hm
    rcases le_total y (pt m) with h|h
    · exact hl x y hz ⟨hm.1,hm.2.1,hm.2.2.1,h⟩
    · exact hr x y hz ⟨hm.1,hm.2.1,h,hm.2.2.2⟩

end Twelve.Ang
end

/-! ## CheckEdge -/
section
/- Check the outer boundary one height interval at a time. The interval
around T uses the strict local minimum. Everywhere else we can certify
strict inequality by evaluating the affine enclosure on the circle. -/

namespace Twelve.Ang

def CoversE (v w : ℕ) : Prop :=
  ∀ y : ℝ, pt v ≤ y → y ≤ pt w → EdgeTest y

theorem nodeE_sound {v w : ℕ} (ok : nodeE v w = true) : CoversE v w := by
  intro y hl hu x hx hb
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · obtain ⟨hv, hw⟩ := of_decide_eq_true h
    have h₁ := (pt_mono hv).trans hl
    have h₂ := hu.trans (pt_mono hw)
    norm_num [pt, scale] at h₁ h₂
    apply outerLocal x y hb hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨p,_,hY⟩ := AF.box_ok (l := 0) (h := 0) (x := 0)
      (v := v) (w := w) (y := y) (by simp [pt_zero]) ⟨hl,hu⟩
    have hX := hY.curve
    have he : Real.sqrt (5-(y+1/2)^2) - 1/2 = x := by
      rw [show 5-(y+1/2)^2 = (x+1/2)^2 by linarith only [hb],
        Real.sqrt_sq (by linarith), add_sub_cancel_right]
    rw [he] at hX
    have hlt := hX.aboveT hY h
    exact ⟨hlt.le,fun heq => (hlt.ne' heq).elim⟩

theorem glueE {v w : ℕ} (h1 : CoversE v ((v+w)/2)) (h2 : CoversE ((v+w)/2) w) :
    CoversE v w := by
  intro y hl hu
  rcases le_total y (pt ((v+w)/2)) with h | h
  · exact h1 y hl h
  · exact h2 y h hu

theorem edge_of_cover (h : CoversE 0 (109*unit)) :
    ∀ y, 0 ≤ y → y ≤ 109/100 → EdgeTest y := by
  intro y hy hu
  exact h y (by rwa [pt_zero])
    (by rwa [show pt (109*unit) = 109/100 by norm_num [pt, unit, scale]])

end Twelve.Ang

namespace Twelve.Ang

theorem checkedE_sound {v w : ℕ} (ht : CheckedE v w) : CoversE v w := by
  induction ht with
  | leaf h => exact nodeE_sound h
  | branch _ _ hl hr => exact glueE hl hr
  | cut m _ _ hl hr =>
    intro y hlo hhi
    rcases le_total y (pt m) with h|h
    · exact hl y hlo h
    · exact hr y h hhi

end Twelve.Ang
end
