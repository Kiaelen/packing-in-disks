import FiveNum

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
  simpa only [zero_add,Set.mem_Ico] using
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
