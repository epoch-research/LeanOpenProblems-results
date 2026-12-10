import Submission.TC.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib

/-! Pole height for total field-valued functions, including zero. -/
namespace Erdos104.FunctionHeight
open TauCeti TauCeti.AlgebraicGeometry
noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-- The effective pole divisor, extended by zero at zero. -/
def poleDiv (f : F) : Divisor k F := by
  classical
  exact if hf : f = 0 then 0 else Divisor.poles hF (Units.mk0 f hf)

@[simp] theorem poleDiv_zero : poleDiv hF 0 = 0 := by simp [poleDiv]
@[simp] theorem coeff_poleDiv (f : F) (v : Place k F) :
    (poleDiv hF f).coeff v = max (-(v.ord f)) 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · simp [poleDiv, hf]

theorem poleDiv_nonneg (f : F) : 0 ≤ poleDiv hF f := by
  apply WeilDivisor.le_iff.mpr; intro v; simp

/-- Total pole degree. It is nonnegative and vanishes on the constant field. -/
def height (f : F) : ℤ := Divisor.degree (poleDiv hF f)

theorem height_nonneg (f : F) : 0 ≤ height hF f :=
  Divisor.degree_nonneg (poleDiv_nonneg hF f)

@[simp] theorem height_zero : height hF 0 = 0 := by simp [height]

theorem product_formula (u : Fˣ) : Divisor.degree (Divisor.principal hF u) = 0 :=
  Divisor.degree_principal hF u

@[simp] theorem height_inv (f : F) : height hF f⁻¹ = height hF f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  let z := Units.mk0 f hf
  have h := product_formula hF z
  rw [← Divisor.zeros_sub_poles hF z, Divisor.degree_sub, sub_eq_zero] at h
  have hinv : Units.mk0 f⁻¹ (inv_ne_zero hf) = z⁻¹ := Units.ext rfl
  simpa only [height, poleDiv, dif_neg hf, dif_neg (inv_ne_zero hf), hinv,
    Divisor.poles_eq_zeros_inv hF z⁻¹, inv_inv] using h

@[simp] theorem poleDiv_neg (f : F) : poleDiv hF (-f) = poleDiv hF f := by
  apply WeilDivisor.ext; intro v; simp [v.ord_neg]

@[simp] theorem height_neg (f : F) : height hF (-f) = height hF f := by simp [height]

@[simp] theorem poleDiv_const (a : k) : poleDiv hF (algebraMap k F a) = 0 := by
  apply WeilDivisor.ext; intro v; simp [v.ord_algebraMap]

@[simp] theorem height_const (a : k) : height hF (algebraMap k F a) = 0 := by simp [height]

@[simp] theorem poleDiv_one : poleDiv hF 1 = 0 := by simpa using poleDiv_const hF 1
@[simp] theorem height_one : height hF 1 = 0 := by simp [height]

theorem height_eq_finrank {f : F} (hf : Transcendental k f) :
    height hF f = (Module.finrank (IntermediateField.adjoin k {f}) F : ℤ) := by
  have hf0 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  rw [height, poleDiv, dif_neg hf0]
  exact Divisor.degree_poles hF (Units.mk0 f hf0) hf

theorem height_eq_zero_iff_alg (f : F) : height hF f = 0 ↔ IsAlgebraic k f := by
  by_cases hf : IsAlgebraic k f
  · refine ⟨fun _ ↦ hf, fun _ ↦ ?_⟩
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    have h := Divisor.principal_eq_zero_of_isAlgebraic hF (z := Units.mk0 f hf0) hf
    simp [height, poleDiv, hf0, Divisor.poles, h]
  · have := hF.finiteDimensional_adjoin hf
    have hpos : 0 < height hF f := by rw [height_eq_finrank hF hf]; exact_mod_cast Module.finrank_pos
    simp [hf, hpos.ne']

theorem poleDiv_mul_le (f g : F) : poleDiv hF (f * g) ≤ poleDiv hF f + poleDiv hF g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simpa using poleDiv_nonneg hF g
  rcases eq_or_ne g 0 with rfl | hg
  · simpa using poleDiv_nonneg hF f
  apply WeilDivisor.le_iff.mpr; intro v
  simp only [coeff_poleDiv, WeilDivisor.coeff_add, v.ord_mul hf hg]; omega

theorem height_mul (f g : F) : height hF (f*g) ≤ height hF f + height hF g := by
  simpa [height] using Divisor.degree_le_of_le (poleDiv_mul_le hF f g)

theorem height_div (f g : F) : height hF (f/g) ≤ height hF f + height hF g := by
  simpa [div_eq_mul_inv] using height_mul hF f g⁻¹

theorem poleDiv_add_le_sup (f g : F) : poleDiv hF (f+g) ≤ poleDiv hF f ⊔ poleDiv hF g := by
  rcases eq_or_ne (f+g) 0 with h | h
  · rw [h, poleDiv_zero]; exact (poleDiv_nonneg hF _).trans le_sup_left
  apply WeilDivisor.le_iff.mpr; intro v
  simp only [WeilDivisor.coeff_sup, coeff_poleDiv]
  have := v.min_ord_le_ord_add h
  omega

theorem height_add (f g : F) : height hF (f+g) ≤ height hF f + height hF g := by
  have hh : poleDiv hF (f+g) ≤ poleDiv hF f + poleDiv hF g := (poleDiv_add_le_sup hF f g).trans
    (sup_le (le_add_of_nonneg_right (poleDiv_nonneg hF _)) (le_add_of_nonneg_left (poleDiv_nonneg hF _)))
  simpa [height] using Divisor.degree_le_of_le hh

theorem height_sub (f g : F) : height hF (f-g) ≤ height hF f + height hF g := by
  simpa [sub_eq_add_neg] using height_add hF f (-g)

@[simp] theorem poleDiv_pow (f : F) (n : ℕ) : poleDiv hF (f^n) = n • poleDiv hF f := by
  apply WeilDivisor.ext; intro v
  simp only [v.ord_pow, WeilDivisor.coeff_nsmul, coeff_poleDiv]
  by_cases h : 0 ≤ v.ord f
  · rw [max_eq_right (neg_nonpos.mpr h), mul_zero, max_eq_right (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) h))]
  · have h' := le_of_not_ge h
    rw [max_eq_left (neg_nonneg.mpr h'), max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h')),
        mul_neg]

@[simp] theorem height_pow (f : F) (n : ℕ) : height hF (f^n) = n * height hF f := by
  simp [height]

/-- On an effective divisor, the RR space is exactly the space of functions with that pole bound. -/
theorem mem_RR_iff {f : F} {D : Divisor k F} (hD : 0 ≤ D) :
    f ∈ riemannRochSpace D ↔ poleDiv hF f ≤ D := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [hD]
  rw [mem_riemannRochSpace_iff_neg_le_ord hf, WeilDivisor.le_iff]
  apply forall_congr'; intro P
  have h := WeilDivisor.coeff_le_coeff hD P
  rw [WeilDivisor.coeff_zero] at h
  rw [coeff_poleDiv]; omega

/-- Over algebraically closed constants, the zero budget of a nonzero function bounds the
number of positive local tags, summed over all distinct places with multiplicity. -/
theorem sum_order_le [IsAlgClosed k] (z : F) (S : Finset (Place k F))
    (n : Place k F → ℕ) (hn : ∀ v ∈ S, (n v : ℤ) ≤ v.ord z) :
    ∑ v ∈ S, (n v : ℤ) ≤ height hF z := by
  classical
  rw [← height_inv, height, Divisor.degree_apply_of_isAlgClosed hF]
  let D := poleDiv hF z⁻¹
  have hz : ∀ v : Place k F, D.coeff v = max (v.ord z) 0 := by
    intro v; simp [D, v.ord_inv]
  change _ ≤ ∑ v ∈ D.support, D v
  calc ∑ v ∈ S, (n v : ℤ) ≤ ∑ v ∈ S, D v := Finset.sum_le_sum fun v hv ↦ by
           change _ ≤ D.coeff v; rw [hz]; exact le_max_of_le_left (hn v hv)
       _ ≤ ∑ v ∈ S ∪ D.support, D v := Finset.sum_le_sum_of_subset_of_nonneg
           Finset.subset_union_left fun v _ _ ↦ by change 0 ≤ D.coeff v; simp [hz]
       _ = ∑ v ∈ D.support, D v := by
           symm
           apply Finset.sum_subset Finset.subset_union_right
           exact fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv

end
end Erdos104.FunctionHeight
