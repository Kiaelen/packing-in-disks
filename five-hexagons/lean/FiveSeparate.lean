import FiveWorld
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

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
