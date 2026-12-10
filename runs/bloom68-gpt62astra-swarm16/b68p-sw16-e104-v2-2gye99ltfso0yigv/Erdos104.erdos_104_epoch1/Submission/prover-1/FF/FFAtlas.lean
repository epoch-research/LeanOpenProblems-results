import Mathlib
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Local derivative bound on a fixed function field

A pair of integral-closure charts gives a finite set of elements whose derivatives dominate
on every place ring. Reducing modulo a uniformizer and iterating the Leibniz rule improves this
to exact unit-clock regularity at every place.
-/

namespace Erdos104.FFAtlas
open TauCeti IsDedekindDomain Polynomial IntermediateField
open scoped WithZero IntermediateField.algebraAdjoinAdjoin

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The subalgebra of integral inputs with bounded derivative, used to propagate a bound
from a generating list. -/
def smallJet (P : Place k F) (D : Derivation k F F) (J : ℤᵐ⁰) : Subalgebra k F where
  carrier := {x | P.valuation x ≤ 1 ∧ P.valuation (D x) ≤ J}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨(P.valuation.map_add _ _).trans (max_le hx hy), ?_⟩
    rw [map_add]
    exact (P.valuation.map_add _ _).trans (max_le hx' hy')
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨by simpa [map_mul] using mul_le_mul' hx hy, ?_⟩
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    apply (P.valuation.map_add _ _).trans
    rw [Valuation.map_mul, Valuation.map_mul]
    exact max_le (by simpa using mul_le_mul' hx hy') (by simpa using mul_le_mul' hy hx')
  algebraMap_mem' c := ⟨P.mem_integers_iff.mp (P.algebraMap_mem_integers c), by simp⟩

private lemma derivative_bound_localized {R : Subalgebra k F} [IsDedekindDomain R]
    [IsFractionRing R F] (P : Place k F) (D : Derivation k F F) (J : ℤᵐ⁰)
    (hR : R ≤ smallJet P D J) {x : F} (hx : x ∈ P.integers) : P.valuation (D x) ≤ J := by
  have hr (a : R) : algebraMap R F a ∈ P.integers := (hR a.property).1
  let p := P.center hr
  let B := HeightOneSpectrum.valuationSubringAtPrime F p
  have hB : B = P.integers := P.valuationSubringAtPrime_eq_integers hr
  have hxb : x ∈ B := hB ▸ hx
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj p.asIdeal.primeCompl (⟨x,hxb⟩ : B)
  have hab' : x * (b.1 : F) = (a : F) := by
    have h := congrArg (algebraMap B F) hab
    simp only [map_mul, ← IsScalarTower.algebraMap_apply R B F,
      ValuationSubring.algebraMap_apply, Subalgebra.algebraMap_eq] at h
    exact h
  have hb1 : P.valuation (b.1 : F) = 1 := by
    apply le_antisymm (hR b.1.property).1
    apply le_of_not_gt
    exact fun hh => b.2 ((P.mem_center_asIdeal hr).mpr hh)
  have hd := congrArg D hab'
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have hsub : (b.1 : F) * D x = D (a : F) - x * D (b.1 : F) := by linear_combination hd
  simpa only [← hsub, Valuation.map_mul, hb1, one_mul] using (P.valuation.map_sub _ _).trans
    (max_le (hR a.property).2 (show P.valuation (x * D (b.1 : F)) ≤ J by
      rw [Valuation.map_mul]; simpa using mul_le_mul' (P.mem_integers_iff.mp hx) (hR b.1.property).2))

private lemma chart_generators [CharZero k] (hF : IsFunctionField k F) {t : F}
    (ht : Transcendental k t) : ∃ s : Finset F, ∀ (P : Place k F), t ∈ P.integers →
    ∀ (D : Derivation k F F) (J : ℤᵐ⁰), (∀ a ∈ s, P.valuation (D a) ≤ J) →
    ∀ x ∈ P.integers, P.valuation (D x) ≤ J := by
  classical
  let A := Algebra.adjoin k ({t} : Set F)
  let B := integralClosure A F
  let R : Subalgebra k F := B.restrictScalars k
  let : IsPrincipalIdealRing A := by
    let e := Subalgebra.equivOfEq _ A (Algebra.adjoin_singleton_eq_range_aeval k t).symm
    exact IsPrincipalIdealRing.of_surjective (e.toAlgHom.comp (aeval t).rangeRestrict)
      (e.surjective.comp (aeval t).rangeRestrict_surjective)
  let : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht
  let : Module.Finite A B := IsIntegralClosure.finite A k⟮t⟯ F B
  let : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  let : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hfg : R.FG := R.fg_iff_finiteType.mpr (inferInstanceAs (Algebra.FiniteType k B))
  let : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain A k⟮t⟯ F B
  let : IsFractionRing R F := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮t⟯ F B
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s, ?_⟩
  intro P hPt D J hsJ x hx
  apply derivative_bound_localized (R := R) P D J _ hx
  rw [← hs]
  apply Algebra.adjoin_le
  intro a ha
  have haR : a ∈ R := hs ▸ Algebra.subset_adjoin ha
  exact ⟨P.mem_integers_iff.mp (P.mem_integers_of_isIntegral_adjoin hPt haR), hsJ a ha⟩

/-- A uniform two-chart bound for derivatives on all valuation rings. -/
theorem exists_finite_controllers [CharZero k] (hF : IsFunctionField k F) :
    ∃ s : Finset F, ∀ (P : Place k F) (D : Derivation k F F) (J : ℤᵐ⁰),
      (∀ a ∈ s, P.valuation (D a) ≤ J) → ∀ x ∈ P.integers, P.valuation (D x) ≤ J := by
  classical
  obtain ⟨t, ht⟩ := hF.exists_transcendental
  obtain ⟨s, hs⟩ := chart_generators hF ht
  obtain ⟨s', hs'⟩ := chart_generators hF (t := t⁻¹) (fun ha => ht (IsAlgebraic.inv_iff.mp ha))
  refine ⟨s ∪ s', fun P D J hJ => ?_⟩
  rcases P.integers.mem_or_inv_mem t with hp | hp
  · exact hs P hp D J (fun a ha => hJ a (Finset.mem_union_left _ ha))
  · exact hs' P hp D J (fun a ha => hJ a (Finset.mem_union_right _ ha))

/-- Split an integral function into a constant residue plus a uniformizer times another
integral function. -/
lemma exists_residue_div [IsAlgClosed k] (hF : IsFunctionField k F) (P : Place k F)
    {π : F} (hπ : P.ord π = 1) {x : F} (hx : x ∈ P.integers) :
    ∃ (c : k) (y : F), y ∈ P.integers ∧ x = algebraMap k F c + π * y := by
  have hp0 : π ≠ 0 := by rintro rfl; simp at hπ
  obtain ⟨c,hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) x hx
  refine ⟨c, (x-algebraMap k F c)/π, P.mem_integers_iff_ord_nonneg.mpr ?_, by field_simp; ring⟩
  by_cases hh : x-algebraMap k F c = 0
  · simp [hh]
  rw [P.ord_div hh hp0, hπ]
  have := (P.valuation_lt_one_iff_ord_pos hh).mp hc
  omega

private lemma finite_cap {s : Finset F} (P : Place k F) (D : Derivation k F F) :
    ∃ n : ℕ, ∀ a ∈ s, P.valuation (D a) ≤ WithZero.exp (n : ℤ) := by
  refine ⟨∑ a ∈ s, (-(P.ord (D a))).toNat, ?_⟩
  intro a ha
  by_cases hz : D a = 0
  · simp [hz]
  rw [P.valuation_eq_exp_neg_ord hz, WithZero.exp_le_exp]
  have hl := Finset.single_le_sum (f := fun a => (-(P.ord (D a))).toNat)
    (fun i (_ : i ∈ s) => Nat.zero_le _) ha
  omega

/-- Bounded derivatives propagate a valuation cap from a uniformizer to the entire DVR.
Even the cap zero (a derivation killing the uniformizer) is allowed. -/
theorem bound_of_bound_uniformizer [IsAlgClosed k] [CharZero k] (hF : IsFunctionField k F)
    (P : Place k F) {π : F} (hπ : P.ord π = 1) (D : Derivation k F F) (b : ℤ)
    (hb : P.valuation (D π) ≤ WithZero.exp b) :
    ∀ x ∈ P.integers, P.valuation (D x) ≤ WithZero.exp b := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_controllers hF
  obtain ⟨n, hn⟩ := finite_cap (s := s) P D
  have hp0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hvp : P.valuation π = WithZero.exp (-1) := by rw [P.valuation_eq_exp_neg_ord hp0, hπ]
  have lower (m : ℕ) : (∀ x ∈ P.integers, P.valuation (D x) ≤ WithZero.exp (b + m)) →
      ∀ x ∈ P.integers, P.valuation (D x) ≤ WithZero.exp b := by
    induction m with
    | zero => simpa only [Nat.cast_zero, add_zero] using id (α := ∀ x ∈ P.integers, P.valuation (D x) ≤ WithZero.exp b)
    | succ m ih =>
      intro hm
      apply ih
      intro x hx
      obtain ⟨c, y, hy, rfl⟩ := exists_residue_div hF P hπ hx
      rw [map_add, D.map_algebraMap, zero_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      apply (P.valuation.map_add _ _).trans
      rw [Valuation.map_mul, Valuation.map_mul, hvp]
      apply max_le
      · calc
          _ ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (b + (m+1 : ℕ)) := mul_le_mul' le_rfl (hm y hy)
          _ = _ := by rw [← WithZero.exp_add]; congr 1; omega
      · calc
          _ ≤ 1 * WithZero.exp b := mul_le_mul' (P.mem_integers_iff.mp hy) hb
          _ ≤ _ := by rw [one_mul, WithZero.exp_le_exp]; omega
  apply lower ((n - b).toNat)
  intro x hx
  apply (hs P D _ hn x hx).trans
  rw [WithZero.exp_le_exp]; omega

/-- A nonzero derivation of a one-dimensional function field in characteristic zero
cannot kill a prime element. -/
theorem deriv_uniformizer_ne_zero [IsAlgClosed k] [CharZero k] (hF : IsFunctionField k F)
    (P : Place k F) {π : F} (hπ : P.ord π = 1) (D : Derivation k F F) (hD : D ≠ 0) : D π ≠ 0 := by
  intro h
  apply hD
  ext x
  have aux (y : F) (hy : y ∈ P.integers) : D y = 0 := by
    by_contra hh
    have hm := bound_of_bound_uniformizer hF P hπ D (-P.ord (D y)-1) (by simp [h]) y hy
    rw [P.valuation_eq_exp_neg_ord hh, WithZero.exp_le_exp] at hm; omega
  rcases P.integers.mem_or_inv_mem x with hx | hx
  · exact aux x hx
  · by_cases hx0 : x = 0
    · simp [hx0]
    have hi := aux x⁻¹ hx
    rw [D.leibniz_inv] at hi
    simpa [smul_eq_mul, hx0] using hi

/-- At every place the derivation divided by its velocity on a uniformizer maps the DVR
into itself. -/
theorem normalized_regular [IsAlgClosed k] [CharZero k] (hF : IsFunctionField k F)
    (P : Place k F) {π : F} (hπ : P.ord π = 1) (D : Derivation k F F) (hD : D ≠ 0)
    {y : F} (hy : y ∈ P.integers) : (D π)⁻¹ * D y ∈ P.integers := by
  have hh := deriv_uniformizer_ne_zero hF P hπ D hD
  have hn : P.valuation (((D π)⁻¹ • D) π) ≤ WithZero.exp 0 := by
    simp [Derivation.smul_apply, smul_eq_mul, hh]
  have ht := bound_of_bound_uniformizer hF P hπ ((D π)⁻¹ • D) 0 hn y hy
  simpa only [P.mem_integers_iff, Derivation.smul_apply, smul_eq_mul, WithZero.exp_zero] using ht

/-- The logarithmic derivative in the normalized local clock has residue equal to the
order of the function. -/
theorem logDeriv_leading [IsAlgClosed k] [CharZero k] (hF : IsFunctionField k F)
    (P : Place k F) {π : F} (hπ : P.ord π = 1) (D : Derivation k F F) (hD : D ≠ 0)
    {x : F} (hx : x ≠ 0) : ∃ u ∈ P.integers,
      π * D x / (x * D π) = (P.ord x : F) + π * u := by
  have hp0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hd := deriv_uniformizer_ne_zero hF P hπ D hD
  obtain ⟨v,hv⟩ := P.exists_eq_zpow_mul_unit (P.isUniformizer_iff_ord_eq_one.mpr hπ) hx
  let a := ((v : P.integers) : F)
  have ha : a ≠ 0 := by
    intro hz; apply v.ne_zero; exact Subtype.ext hz
  have hu := normalized_regular hF P hπ D hD (y := a) v.val.property
  have hvv : P.valuation a = 1 := P.isUnit_iff_valuation_eq_one.mp v.isUnit
  refine ⟨(D π)⁻¹ * D a / a, ?_, ?_⟩
  · rw [P.mem_integers_iff, map_div₀, hvv, div_one]; exact hu
  · let m := P.ord x
    change π * D x / (x * D π) = (m : F) + _
    have heq : x = π^m * a := hv
    conv_lhs => rw [heq, D.leibniz, D.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul, zpow_sub₀ hp0, zpow_one]
    field_simp
    ring

/-- Away from a zero order the derivative changes order by precisely minus one in the
uniformizer clock. -/
theorem ord_deriv [IsAlgClosed k] [CharZero k] (hF : IsFunctionField k F)
    (P : Place k F) {π : F} (hπ : P.ord π = 1) (D : Derivation k F F) (hD : D ≠ 0)
    {x : F} (h : P.ord x ≠ 0) :
    D x ≠ 0 ∧ P.ord (D x) = P.ord x - 1 + P.ord (D π) := by
  let : CharZero F := Algebra.charZero_of_charZero k F
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ
  have hd := deriv_uniformizer_ne_zero hF P hπ D hD
  obtain ⟨u,hu,he⟩ := logDeriv_leading hF P hπ D hD hx
  have hm : (P.ord x : F) ≠ 0 := Int.cast_ne_zero.mpr h
  have hh : P.ord ((P.ord x : ℤ) : F) = 0 := by
    simpa only [map_intCast] using P.ord_algebraMap ((P.ord x : ℤ) : k)
  have hvm : P.valuation ((P.ord x : ℤ) : F) = 1 := by simp [P.valuation_eq_exp_neg_ord hm, hh]
  have hp : P.valuation π < 1 := (P.valuation_lt_one_iff_ord_pos hπ0).mpr (by omega)
  have hv : P.valuation (π*u) < P.valuation ((P.ord x : ℤ) : F) := by
    rw [Valuation.map_mul, hvm]
    calc _ ≤ P.valuation π * 1 := mul_le_mul' le_rfl (P.mem_integers_iff.mp hu)
         _ < _ := by simpa using hp
  have hval := P.valuation.map_add_eq_of_lt_left hv
  rw [← he, hvm] at hval
  have hd' : D x ≠ 0 := by intro hh; simp [hh] at hval
  have hx' := P.ord_eq_iff_valuation_eq_exp_neg (div_ne_zero (mul_ne_zero hπ0 hd') (mul_ne_zero hx hd)) (n := 0)
  rw [neg_zero, WithZero.exp_zero] at hx'
  have hh' := hx'.2 hval
  rw [P.ord_div (mul_ne_zero hπ0 hd') (mul_ne_zero hx hd), P.ord_mul hπ0 hd', P.ord_mul hx hd] at hh'
  exact ⟨hd', by omega⟩

/-- Outside a finite set a nonzero derivation takes *every* local uniformizer to a unit. -/
theorem finite_clock_defect [IsAlgClosed k] [CharZero k] (hF : IsFunctionField k F)
    (D : Derivation k F F) (hD : D ≠ 0) :
    {P : Place k F | ∃ π : F, P.ord π = 1 ∧ P.ord (D π) ≠ 0}.Finite := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_controllers hF
  obtain ⟨t, ht⟩ : ∃ t, D t ≠ 0 := by by_contra! h; exact hD (by ext; simp [h])
  have hc := s.finite_toSet.biUnion fun g _ => Place.finite_setOf_ord_ne_zero hF (D g)
  refine ((hc.union (Place.finite_setOf_ord_ne_zero hF t)).union
    (Place.finite_setOf_ord_ne_zero hF (D t))).subset ?_
  intro P hP
  by_contra hbad
  have hb : (∀ g ∈ s, P.ord (D g) = 0) ∧ P.ord t = 0 ∧ P.ord (D t) = 0 := by
    simpa only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      ne_eq, not_not, Finset.mem_coe, and_assoc] using hbad
  obtain ⟨π, hπ, hdiffer⟩ := hP
  have hπv := deriv_uniformizer_ne_zero hF P hπ D hD
  have hi := hs P D 1 (fun g hg => P.mem_integers_iff.mp
    (P.mem_integers_iff_ord_nonneg.mpr (hb.1 g hg).ge)) π (P.mem_integers_iff_ord_nonneg.mpr (by omega))
  have lo := P.mem_integers_iff_ord_nonneg.mp (P.mem_integers_iff.mpr hi)
  have hj := P.mem_integers_iff_ord_nonneg.mp (normalized_regular hF P hπ D hD
    (y := t) (P.mem_integers_iff_ord_nonneg.mpr hb.2.1.ge))
  rw [P.ord_mul (inv_ne_zero hπv) ht, P.ord_inv] at hj
  exact hdiffer (by omega)

end Erdos104.FFAtlas
