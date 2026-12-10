import Submission.Proof.HeightContact
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations

/-!
# Classes at positive projective precision

Use the chart `[f:1]` on integral functions and `[1:1/f]` at poles. Reduce the
finite chart coordinate modulo the ideal of functions vanishing to precision `n`.
The two charts here are disjoint: in the second we only ever use reciprocals of
poles. At positive precision their reductions cannot be equal to finite points.
-/

namespace Audit104.Height.Place
noncomputable section
open scoped WithZero Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- The valuation ideal of order at least `n`, including zero, despite `ord 0 = 0`. -/
def precisionIdeal (n : ℕ) : Ideal P.integers where
  carrier := {a | P.valuation (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (P.valuation.map_add (a : F) b).trans (max_le ha hb)
  smul_mem' r b hb := calc
    P.valuation ((r : F) * b) = P.valuation r * P.valuation b := P.valuation.map_mul _ _
    _ ≤ 1 * WithZero.exp (-(n : ℤ)) := mul_le_mul' (P.mem_integers_iff.mp r.2) hb
    _ = _ := one_mul _

theorem mem_precisionIdeal {a : P.integers} (ha : (a : F) ≠ 0) (n : ℕ) :
    a ∈ P.precisionIdeal n ↔ (n : ℤ) ≤ P.ord (a : F) := by
  change P.valuation (a : F) ≤ WithZero.exp (-(n : ℤ)) ↔ _
  rw [P.valuation_eq_exp_neg_ord ha, WithZero.exp_le_exp, neg_le_neg_iff]

/-- This really is reduction modulo `𝔪_P ^ n`. Surjectivity of the normalized
valuation, not a choice of external uniformizing variable, supplies a generator. -/
theorem precisionIdeal_eq_pow (n : ℕ) :
    P.precisionIdeal n = IsLocalRing.maximalIdeal P.integers ^ n := by
  obtain ⟨t, ht⟩ := P.ord_surjective 1
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  let u : P.integers := ⟨t, P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩
  have hpow (j : ℕ) : P.ord (t ^ j) = j := by
    have h := Valuation.ord_zpow P.valuation t (j : ℤ)
    change P.ord (t ^ (j : ℤ)) = (j : ℤ) * P.ord t at h
    simpa only [zpow_natCast, ht, mul_one] using h
  have hspan (j : ℕ) : P.precisionIdeal j = Ideal.span {u ^ j} := by
    ext a
    rw [Ideal.mem_span_singleton]
    rcases eq_or_ne (a : F) 0 with ha | ha
    · have : a = 0 := Subtype.ext ha
      simp [this]
    rw [P.mem_precisionIdeal ha]
    constructor
    · intro h
      have hm : (a : F) / t ^ j ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by
        rw [P.ord_div ha (pow_ne_zero _ ht0), hpow]; omega)
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      change (a : F) = t ^ j * ((a : F) / t ^ j)
      field_simp
    · rintro ⟨b, rfl⟩
      change (j : ℤ) ≤ P.ord (t ^ j * (b : F))
      have hb : (b : F) ≠ 0 := fun h ↦ ha (show t ^ j * (b : F) = 0 by rw [h, mul_zero])
      rw [P.ord_mul (pow_ne_zero _ ht0) hb, hpow]
      exact le_add_of_nonneg_right (P.mem_integers_iff_ord_nonneg.mp b.2)
  have hone : P.precisionIdeal 1 = IsLocalRing.maximalIdeal P.integers := by
    ext a
    rcases eq_or_ne (a : F) 0 with ha | ha
    · have : a = 0 := Subtype.ext ha; simp [this]
    rw [P.mem_precisionIdeal ha]
    have hm : a ∈ IsLocalRing.maximalIdeal P.integers ↔ P.valuation (a : F) < 1 :=
      _root_.Valuation.mem_maximalIdeal_iff (v := P.valuation)
    rw [hm, P.valuation_lt_one_iff_ord_pos ha]
    omega
  rw [← hone, hspan 1, pow_one, Ideal.span_singleton_pow, hspan]

/-- Chart tag and residue of the integral chart coordinate to `n` orders. -/
def reduction (n : ℕ) (f : F) :
    (P.integers ⧸ P.precisionIdeal n) ⊕ (P.integers ⧸ P.precisionIdeal n) :=
  if h : 0 ≤ P.ord f then
    Sum.inl <| Ideal.Quotient.mk _ ⟨f, P.mem_integers_iff_ord_nonneg.mpr h⟩
  else Sum.inr <| Ideal.Quotient.mk _ ⟨f⁻¹, P.mem_integers_iff_ord_nonneg.mpr (by
    rw [P.ord_inv]; omega)⟩

/-- Equality of reductions, tested on genuinely distinct functions. -/
theorem reduction_eq_iff_of_ne {n : ℕ} (hn : 0 < n) {f g : F} (hne : f ≠ g) :
    P.reduction n f = P.reduction n g ↔ n ≤ P.contact f g := by
  by_cases hf : 0 ≤ P.ord f <;> by_cases hg : 0 ≤ P.ord g
  · simp only [reduction, dif_pos hf, dif_pos hg, Sum.inl.injEq, Ideal.Quotient.eq]
    rw [P.mem_precisionIdeal (sub_ne_zero.mpr hne)]
    have he := P.cast_contact_of_integral hne hf hg
    change (n : ℤ) ≤ P.ord (f - g) ↔ _
    omega
  · simp [reduction, hf, hg, P.contact_of_integral_pole hf (lt_of_not_ge hg), hn.ne']
  · rw [P.contact_comm, P.contact_of_integral_pole hg (lt_of_not_ge hf)]
    simp [reduction, hf, hg, hn.ne']
  · simp only [reduction, dif_neg hf, dif_neg hg, Sum.inr.injEq, Ideal.Quotient.eq]
    have hi : f⁻¹ ≠ g⁻¹ := inv_injective.ne hne
    rw [P.mem_precisionIdeal (sub_ne_zero.mpr hi)]
    have he := P.cast_contact_of_poles hne (lt_of_not_ge hf) (lt_of_not_ge hg)
    change (n : ℤ) ≤ P.ord (f⁻¹ - g⁻¹) ↔ _
    omega

/-- On the diagonal precision is unlimited, not the junk value of `contact f f`. -/
theorem reduction_eq_iff {n : ℕ} (hn : 0 < n) (f g : F) :
    P.reduction n f = P.reduction n g ↔ f = g ∨ n ≤ P.contact f g := by
  rcases eq_or_ne f g with rfl | h
  · simp
  · simpa only [h, false_or] using P.reduction_eq_iff_of_ne hn h

/-- A key in a *single* type, independent of place and depth, e.g. for a finite table. -/
def classKey (n : ℕ) (f : F) : Set F := {a | P.reduction n a = P.reduction n f}

theorem classKey_eq_iff (n : ℕ) (f g : F) :
    P.classKey n f = P.classKey n g ↔ P.reduction n f = P.reduction n g := by
  constructor
  · intro h
    have hf : f ∈ P.classKey n f := rfl
    change f ∈ P.classKey n g
    rwa [← h]
  · intro h; unfold classKey; rw [h]

/-- The real threshold in the layer integrals (no off-by-one at integral depths). -/
theorem classKey_eq_iff_real {t : ℝ} (ht : 0 < t) (f g : F) :
    P.classKey ⌈t⌉₊ f = P.classKey ⌈t⌉₊ g ↔ f = g ∨ t ≤ (P.contact f g : ℝ) := by
  rw [P.classKey_eq_iff, P.reduction_eq_iff (Nat.ceil_pos.mpr ht), Nat.ceil_le]

theorem contact_equivalence {t : ℝ} (ht : 0 < t) :
    Equivalence (fun f g : F ↦ f = g ∨ t ≤ (P.contact f g : ℝ)) := by
  simp_rw [← P.classKey_eq_iff_real ht]
  exact ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Tick `j` represents the *open* half-unit interval starting at `j/2`;
this is exactly the label test of `Research104.PoleLayerBasic`. -/
theorem classKey_eq_iff_tick (j : ℕ) {f g : F} (h : f ≠ g) :
    P.classKey (j / 2 + 1) f = P.classKey (j / 2 + 1) g ↔ j < 2 * P.contact f g := by
  rw [P.classKey_eq_iff, P.reduction_eq_iff_of_ne (by omega) h]
  omega

end
end Audit104.Height.Place
