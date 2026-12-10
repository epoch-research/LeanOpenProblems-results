import Submission.Projection9
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-! CurvePlace9. -/

namespace Erdos101.CurvePlace9
noncomputable section
open TauCeti TauCeti.AlgebraicGeometry Erdos101.HeightContact9
open Finset Real
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def val (P : Place k F) (x : F) : ℝ := by
  classical
  exact if x = 0 then 0 else Real.exp (-(P.ord x : ℝ))

private lemma val_nn (P : Place k F) (x : F) : 0 ≤ val P x := by
  classical
  by_cases h : x = 0 <;> simp [val,h,Real.exp_nonneg]

private lemma val_narch (P : Place k F) (x y : F) : val P (x+y) ≤ max (val P x) (val P y) := by
  classical
  by_cases hx : x = 0
  · subst x; simpa only [zero_add] using (le_max_right (val P 0) (val P y))
  by_cases hy : y = 0
  · subst y; simpa only [add_zero] using (le_max_left (val P x) (val P 0))
  by_cases hxy : x+y = 0
  · rw [hxy, val, if_pos rfl]; exact (val_nn P x).trans (le_max_left ..)
  have hv := P.min_ord_le_ord_add hxy
  simp only [val, if_neg hx, if_neg hy, if_neg hxy]
  rcases le_total (P.ord x) (P.ord y) with h|h
  · rw [min_eq_left h] at hv
    exact ((Real.exp_le_exp.mpr <| neg_le_neg (Int.cast_le.mpr hv))).trans (le_max_left ..)
  · rw [min_eq_right h] at hv
    exact ((Real.exp_le_exp.mpr <| neg_le_neg (Int.cast_le.mpr hv))).trans (le_max_right ..)

def abv (P : Place k F) : AbsoluteValue F ℝ where
  toFun := val P
  map_mul' := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [val,hx,hy,P.ord_mul,Real.exp_add,mul_comm]
  nonneg' := val_nn P
  eq_zero' := by intro x; by_cases hx : x = 0 <;> simp [val,hx,Real.exp_ne_zero]
  add_le' := by
    intro x y; exact (val_narch P x y).trans (max_le (le_add_of_nonneg_right (val_nn P y)) (le_add_of_nonneg_left (val_nn P x)))

lemma nonarch (P : Place k F) : IsNonarchimedean (abv P) := val_narch P

lemma log_abv (P : Place k F) (x : F) : Real.log (abv P x) = -(P.ord x : ℝ) := by
  by_cases h : x = 0
  · simp [h]
  · change Real.log (val P x) = _; simp [val,h]

lemma const_le (P : Place k F) (z : k) : abv P (algebraMap k F z) ≤ 1 := by
  by_cases h : z = 0
  · simp [h]
  · change val P _ ≤ _
    simp [val, (show algebraMap k F z ≠ 0 by simpa only [map_zero] using (algebraMap k F).injective.ne h),
      P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (x := z))]

lemma finite_nonunit (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) :
    {p : Place k F | abv p x ≠ 1}.Finite := by
  let z := Units.mk0 x hx
  refine ((Divisor.principal hF z).support.finite_toSet).subset ?_
  intro p hp
  change p ∈ (Divisor.principal hF z).support
  rw [Divisor.mem_support_principal_iff]
  intro h; apply hp
  change p.ord x = 0 at h
  change val p x = 1
  simp [val,hx,h]

lemma sum_degree (D : Divisor k F) (S : Finset (Place k F)) (h : D.support ⊆ S) :
    ∑ p ∈ S, (p.degree : ℝ) * (D.coeff p : ℝ) = (Divisor.degree D : ℝ) := by
  have e : ∑ p ∈ S, D p * (p.degree : ℤ) = Divisor.degree D := by
    rw [Divisor.degree_eq_sum_support]
    exact (sum_subset h (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zero_mul])).symm
  simpa only [WeilDivisor.coeff, mul_comm] using (show (∑ p ∈ S, (D p : ℝ) * (p.degree : ℝ)) = _ by exact_mod_cast e)

lemma product_formula (hF : IsFunctionField k F) (z : Fˣ) (S : Finset (Place k F))
    (h : (Divisor.principal hF z).support ⊆ S) :
    ∑ p ∈ S, (p.degree : ℝ) * Real.log (abv p (z : F)) = 0 := by
  have hs := sum_degree _ _ h
  simp only [Divisor.coeff_principal, Divisor.degree_principal, Int.cast_zero] at hs
  simp only [log_abv, mul_neg, sum_neg_distrib, hs, neg_zero]

section Coordinates
variable {I : Type*} [Finite I] [Nonempty I]

def pivot (P : Place k F) (x : I → F) : I :=
  (exists_eq_ciSup_of_finite (f := fun i => abv P (x i))).choose

lemma pivot_attains (P : Place k F) (x : I → F) : abv P (x (pivot P x)) = box (abv P) x :=
  (exists_eq_ciSup_of_finite (f := fun i => abv P (x i))).choose_spec

lemma pivot_nonzero (P : Place k F) {x : I → F} (hx : x ≠ 0) : x (pivot P x) ≠ 0 := by
  intro hz; exact (box_pos (abv P) hx).ne' (by rw [← pivot_attains, hz, map_zero])

def ordBox (P : Place k F) (x : I → F) : ℤ := P.ord (x (pivot P x))

lemma log_box (P : Place k F) (x : I → F) : log (box (abv P) x) = -(ordBox P x : ℝ) := by
  rw [←pivot_attains,log_abv]; rfl

lemma ordBox_le (P : Place k F) (x : I → F) (i : I) (hi : x i ≠ 0) :
    ordBox P x ≤ P.ord (x i) := by
  have h := Real.log_le_log ((abv P).pos hi) (coord_le (abv P) x i)
  rw [log_abv, log_box, neg_le_neg_iff] at h
  exact_mod_cast h

lemma finite_ord (hF : IsFunctionField k F) (z : F) : {p : Place k F | p.ord z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz]
  · exact ((Divisor.principal hF (Units.mk0 z hz)).support.finite_toSet).subset
      fun _ hp => (Divisor.mem_support_principal_iff _).mpr hp

lemma finite_ordBox (hF : IsFunctionField k F) (x : I → F) :
    (Function.support (fun P : Place k F => ordBox P x)).Finite :=
  (Set.finite_iUnion (fun i => finite_ord hF (x i))).subset
    fun p hp => Set.mem_iUnion.mpr ⟨pivot p x,hp⟩

def content (hF : IsFunctionField k F) (x : I → F) : Divisor k F :=
  Finsupp.ofSupportFinite (fun p => ordBox p x) (finite_ordBox hF x)

@[simp] lemma coeff_content (hF : IsFunctionField k F) (x : I → F) (p : Place k F) :
    (content hF x).coeff p = ordBox p x := rfl

def height (hF : IsFunctionField k F) (x : I → F) : ℤ := -Divisor.degree (content hF x)

lemma content_scaling (hF : IsFunctionField k F) (z : Fˣ) (x : I → F) (hx : x ≠ 0) :
    content hF ((z : F) • x) = Divisor.principal hF z + content hF x := by
  apply WeilDivisor.ext; intro p
  rw [WeilDivisor.coeff_add, coeff_content, Divisor.coeff_principal, coeff_content]
  have e := log_box_scale (abv p) hx z.ne_zero
  simp only [log_box,log_abv] at e
  exact_mod_cast (by linarith : (ordBox p ((z : F) • x) : ℝ) = p.ord (z : F) + ordBox p x)

lemma height_scaling (hF : IsFunctionField k F) (z : Fˣ) (x : I → F) (hx : x ≠ 0) :
    height hF ((z : F) • x) = height hF x := by simp [height, content_scaling hF z x hx]

lemma content_le_principal (hF : IsFunctionField k F) (x : I → F) (i : I) (hi : x i ≠ 0) :
    content hF x ≤ Divisor.principal hF (Units.mk0 (x i) hi) := by
  apply Finsupp.le_def.mpr; intro p
  change (content hF x).coeff p ≤ (Divisor.principal hF (Units.mk0 (x i) hi)).coeff p
  simpa only [coeff_content,Divisor.coeff_principal,Units.val_mk0] using ordBox_le p x i hi

lemma height_nonneg (hF : IsFunctionField k F) {x : I → F} (hx : x ≠ 0) : 0 ≤ height hF x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have h := Divisor.degree_le_of_le (content_le_principal hF x j hj)
  simpa [height] using h

lemma coord_mem_rr (hF : IsFunctionField k F) (x : I → F) (i : I) :
    x i ∈ riemannRochSpace (-content hF x) := by
  apply mem_riemannRochSpace_iff.mpr; intro p
  by_cases hi : x i = 0
  · simp [hi]
  · rw [p.valuation_eq_exp_neg_ord hi,WeilDivisor.coeff_neg,coeff_content,WithZero.exp_le_exp,neg_le_neg_iff]
    exact ordBox_le p x i hi

theorem chart_budget (hF : IsFunctionField k F) (x : I → F) (j : I) (hj : x j ≠ 0) :
    ∃ D : Divisor k F, 0 ≤ D ∧ Divisor.degree D = height hF x ∧
      ∀ i, x i / x j ∈ riemannRochSpace D := by
  have hx : x ≠ 0 := fun h => hj (congrFun h j)
  let z := (Units.mk0 (x j) hj)⁻¹
  let y := (z : F) • x
  have hy (i : I) : y i = x i / x j := by simp [y,z,smul_eq_mul,div_eq_inv_mul]
  have hyj : y j = 1 := by simp [hy,hj]
  have hcz : content hF y ≤ 0 := by
    have he := content_le_principal hF y j (hyj ▸ one_ne_zero)
    have hu : Units.mk0 (y j) (hyj ▸ one_ne_zero) = 1 := by ext; exact hyj
    simpa only [hu,Divisor.principal_one] using he
  refine ⟨-content hF y, neg_nonneg.mpr hcz, ?_, fun i => hy i ▸ coord_mem_rr hF y i⟩
  rw [Divisor.degree_neg]; exact height_scaling hF z x hx

end Coordinates

section Project
variable {d : ℕ} [Nonempty (Fin d)] {A k₀ : Type*} [Finite A]
    [Field k₀] [Infinite k₀] [Algebra k₀ k] [Algebra k₀ F] [IsScalarTower k₀ k F]

theorem plane_catalog (hF : IsFunctionField k F) (x : A → Fin d → F) (hx : ∀ a, x a ≠ 0) :
    ∃ w : Fin 3 → k₀, let q := fun a => Projection9.proj w (x a)
      (∀ a, q a 0 ≠ 0) ∧ (∀ a, content hF (q a) = content hF (x a)) ∧
      (∀ a b, wedge (q a) (q b) ≠ 0 ↔ wedge (x a) (x b) ≠ 0) ∧
      (∀ j : Fin 3 → A, LinearIndependent F (q ∘ j) ↔ LinearIndependent F (x ∘ j)) ∧
      (∀ (p : Place k F) a b, wedge (x a) (x b) ≠ 0 → contact (abv p) (x a) (x b) ≤ contact (abv p) (q a) (q b)) ∧
      ∀ a, ∃ D : Divisor k F, 0 ≤ D ∧ Divisor.degree D = height hF (x a) ∧
        ∀ i, q a i / q a 0 ∈ riemannRochSpace D := by
  have htriv (p : Place k F) (c : k₀) : abv p (algebraMap k₀ F c) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply k₀ k F c]; exact const_le p _
  obtain ⟨w,h0,hbox,h2,h3,hcontact⟩ := Projection9.simultaneous_contacts abv nonarch htriv
    (fun x hx => finite_nonunit hF hx) x hx
  have dc (a : A) : content hF (Projection9.proj w (x a)) = content hF (x a) := by
    apply WeilDivisor.ext; intro p
    have hl := congrArg Real.log (hbox p a)
    simp only [log_box,neg_inj,Int.cast_inj] at hl
    exact hl
  refine ⟨w,h0,dc,h2,h3,hcontact,?_⟩
  intro a
  obtain ⟨D,hd,he,hi⟩ := chart_budget hF (Projection9.proj w (x a)) 0 (h0 a)
  refine ⟨D,hd,he.trans ?_,hi⟩
  exact congrArg (fun D => -Divisor.degree D) (dc a)
end Project

section Walk
lemma coeff_abs (D : Divisor k F) (p : Place k F) : (|D|).coeff p = |D.coeff p| := by
  exact WeilDivisor.coeff_sup D (-D) p

lemma degree_abs_principal (hF : IsFunctionField k F) (z : Fˣ) :
    Divisor.degree |Divisor.principal hF z| = 2 * Divisor.degree (Divisor.poles hF z) := by
  have h := congrArg Divisor.degree (Divisor.zeros_sub_poles hF z)
  rw [Divisor.degree_sub,Divisor.degree_principal] at h
  rw [←posPart_add_negPart,Divisor.degree_add]
  change Divisor.degree (Divisor.zeros hF z) + Divisor.degree (Divisor.poles hF z) = _
  omega

lemma principal_prod {E : Type*} [Fintype E] (hF : IsFunctionField k F) (g : E → Fˣ) :
    Divisor.principal hF (∏ i, g i) = ∑ i, Divisor.principal hF (g i) := by
  classical
  suffices ∀ s : Finset E, Divisor.principal hF (∏ i ∈ s, g i) = ∑ i ∈ s, Divisor.principal hF (g i) from this univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [prod_insert hi, sum_insert hi, Divisor.principal_mul, ih]

theorem cycle_degree {E A : Type*} [Fintype E] (hF : IsFunctionField k F) (M : A → Divisor k F)
    (src : E → A) (next : E ≃ E) (g : E → Fˣ) :
    2 * Divisor.degree (Divisor.poles hF (∏ e, g e)) ≤
      ∑ e, Divisor.degree |M (src e) - M (src (next e)) - Divisor.principal hF (g e)| := by
  let h (e) := M (src e) - M (src (next e)) - Divisor.principal hF (g e)
  have hs : (∑ e, h e) = -Divisor.principal hF (∏ e, g e) := by
    simp only [h, sum_sub_distrib,next.sum_comp (fun e => M (src e)),sub_self,zero_sub,principal_prod]
  have H : |∑ e, h e| ≤ ∑ e, |h e| := by
    apply Finsupp.le_def.mpr; intro p
    change (|∑ e, h e|).coeff p ≤ (∑ e, |h e|) p
    rw [coeff_abs]; simp only [WeilDivisor.coeff,Finsupp.finsetSum_apply]
    exact abs_sum_le_sum_abs (fun e => h e p) univ
  have H' := Divisor.degree_le_of_le H
  rw [hs,abs_neg,degree_abs_principal,map_sum] at H'
  exact H'

theorem error_le_contacts (hF : IsFunctionField k F) {I : Type*} [Finite I] [Nonempty I]
    (M N : Divisor k F) (p : Place k F) (x y b : I → F) (c g : Fˣ)
    (hδ : M.coeff p - N.coeff p = ordBox p x - ordBox p y) (hw : wedge x y ≠ 0)
    (hb : b = (c : F) • (x - (g : F) • y)) :
    ((|M - N - Divisor.principal hF g|).coeff p : ℝ) ≤ contact (abv p) x b + contact (abv p) y b := by
  have hh := gain_abs_le_contacts _ (nonarch p) hw c.ne_zero g.ne_zero hb
  rw [log_box,log_box,log_abv] at hh
  rw [coeff_abs,WeilDivisor.coeff_sub,WeilDivisor.coeff_sub,Divisor.coeff_principal,hδ, Int.cast_abs, Int.cast_sub,Int.cast_sub]
  convert hh using 1
  rw [abs_eq_abs]; right; ring

end Walk

section Depths
variable {I : Type*} [Finite I] [Nonempty I]

def depth (P : Place k F) (x y : I → F) : ℤ := ordBox P (wedge x y) - ordBox P x - ordBox P y

lemma contact_eq_depth (P : Place k F) (x y : I → F) : contact (abv P) x y = (depth P x y : ℝ) := by
  simp only [contact,depth,log_box,Int.cast_sub]; ring

lemma depth_nonneg (P : Place k F) {x y : I → F} (hw : wedge x y ≠ 0) : 0 ≤ depth P x y := by
  have H := contact_nonneg (abv P) (nonarch P) hw
  rw [contact_eq_depth] at H; exact_mod_cast H

lemma sum_log_box (hF : IsFunctionField k F) (x : I → F) {S : Finset (Place k F)}
    (hs : (content hF x).support ⊆ S) : ∑ p ∈ S, (p.degree : ℝ) * log (box (abv p) x) = height hF x := by
  simpa only [height,Int.cast_neg,log_box,mul_neg,sum_neg_distrib,neg_inj,coeff_content]
    using sum_degree (content hF x) S hs

theorem pair_cap (hF : IsFunctionField k F) (S : Finset (Place k F)) (x y : I → F) (hw : wedge x y ≠ 0) :
    ∑ p ∈ S, (p.degree : ℤ) * depth p x y ≤ height hF x + height hF y := by
  classical
  let T := S ∪ (content hF x).support ∪ (content hF y).support ∪ (content hF (wedge x y)).support
  have sx : (content hF x).support ⊆ T := fun p h => by simp [T,h]
  have sy : (content hF y).support ⊆ T := fun p h => by simp [T,h]
  have sw : (content hF (wedge x y)).support ⊆ T := fun p h => by simp [T,h]
  have ss : S ⊆ T := fun p h => by simp [T,h]
  have hc : ∑ p ∈ T, (p.degree : ℝ) * (depth p x y : ℝ) = ↑(height hF x) + ↑(height hF y) - ↑(height hF (wedge x y)) := by
    simp only [← contact_eq_depth,contact,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
      sum_log_box hF _ sx,sum_log_box hF _ sy,sum_log_box hF _ sw]
  have HC : ∑ p ∈ T, (p.degree : ℤ) * depth p x y = height hF x + height hF y - height hF (wedge x y) := by exact_mod_cast hc
  exact (sum_le_sum_of_subset_of_nonneg ss (fun i _ _ => mul_nonneg (Int.natCast_nonneg _) (depth_nonneg i hw))).trans
    (HC.le.trans (sub_le_self _ (height_nonneg hF hw)))

theorem matching_scalar (p : Place k F) (x y : I → F) (hy : y ≠ 0) :
    ∃ s : F, p.valuation s ≤ WithZero.exp (ordBox p y - ordBox p x) ∧
      (∀ i, p.valuation (x i - s*y i) ≤ WithZero.exp (-ordBox p x - depth p x y)) := by
  classical
  let j := pivot p y
  have hj : y j ≠ 0 := pivot_nonzero p hy
  refine ⟨x j / y j, ?_,?_⟩
  · by_cases h : x j = 0
    · simp [h]
    · rw [p.valuation_eq_exp_neg_ord (div_ne_zero h hj),p.ord_div h hj,WithZero.exp_le_exp]
      have H := ordBox_le p x j h
      change - (p.ord (x j) - ordBox p y) ≤ _; omega
  · intro i
    have he : x i - x j / y j * y i = wedge x y (i,j) / y j := by
      unfold wedge; field_simp
    rw [he]
    by_cases hw : wedge x y (i,j) = 0
    · simp [hw]
    · rw [p.valuation_eq_exp_neg_ord (div_ne_zero hw hj),p.ord_div hw hj,WithZero.exp_le_exp]
      have H := ordBox_le p (wedge x y) (i,j) hw
      change -(p.ord (wedge x y (i,j)) - ordBox p y) ≤ -ordBox p x - (ordBox p (wedge x y) - ordBox p x - ordBox p y)
      omega

lemma err_coeff_le_depth (hF : IsFunctionField k F) (M N : Divisor k F) (p : Place k F)
    (x y b : I → F) (c g : Fˣ) (hδ : M.coeff p - N.coeff p = ordBox p x - ordBox p y)
    (hw : wedge x y ≠ 0) (hb : b = (c : F) • (x - (g : F) • y)) :
    (|M - N - Divisor.principal hF g|).coeff p ≤ depth p x b + depth p y b := by
  have h := error_le_contacts hF M N p x y b c g hδ hw hb
  simp only [contact_eq_depth] at h; exact_mod_cast h

theorem unary_divisors (hF : IsFunctionField k F) {A : Type*} (ref : A)
    (x : A → I → F) (X : Place k F → A → I → F) (B : Finset (Place k F))
    (h : ∀ p ∉ B, ∃ c : ℝ, ∀ a, log (box (abv p) (X p a)) = log (box (abv p) (x a)) + c) :
    ∃ M : A → Divisor k F, ∀ p a b, (M a).coeff p - (M b).coeff p = ordBox p (X p a) - ordBox p (X p b) := by
  classical
  let n (a : A) (p : Place k F) : ℤ := ordBox p (X p a) - ordBox p (X p ref) + ordBox p (x ref)
  have hn (a : A) (p : Place k F) (hp : p ∉ B) : n a p = ordBox p (x a) := by
    obtain ⟨c,hc⟩ := h p hp
    have Za := hc a; have Zr := hc ref
    simp only [log_box] at Za Zr
    exact_mod_cast (by linarith : (ordBox p (X p a) : ℝ) - ordBox p (X p ref) + ordBox p (x ref) = ordBox p (x a))
  have hf (a : A) : (Function.support (n a)).Finite := by
    apply ((B ∪ (content hF (x a)).support).finite_toSet).subset
    intro p hp; by_cases he : p ∈ B
    · exact mem_union_left _ he
    · refine mem_union_right _ (WeilDivisor.mem_support_iff.mpr ?_)
      change ordBox p (x a) ≠ 0; rw [←hn a p he]; exact hp
  refine ⟨fun a => Finsupp.ofSupportFinite (n a) (hf a), ?_⟩
  intro p a b; change n a p - n b p = _; simp only [n]; omega

end Depths

end
end Erdos101.CurvePlace9
