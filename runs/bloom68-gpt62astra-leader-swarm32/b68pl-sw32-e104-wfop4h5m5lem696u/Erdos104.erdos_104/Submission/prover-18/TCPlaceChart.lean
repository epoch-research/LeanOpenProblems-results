import Submission.PlaceChart
import Submission.TC.FieldTheory.FunctionField.Place.Degree

/-! # Laurent charts for Tau Ceti places

The valuation ring of a place is a DVR, and its residue field is finite over the
constants of a function field. Thus `PlaceChart.Data.exists_normalized_chart`
applies when the constants are algebraically closed. Both `Place.ord` and
`HahnSeries.order` take the value `0` at zero.
-/

namespace Erdos104.TCPlaceChart

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

/-- Expand at `w` using the specified order-one element `π` as Laurent variable. -/
theorem exists_normalized_chart (hK : TauCeti.IsFunctionField k K) (w : TauCeti.Place k K)
    (π : K) (hπ : w.ord π = 1) :
    ∃ φ : K →ₐ[k] LaurentSeries k, (∀ x : K, (φ x).order = w.ord x) ∧
      φ π = HahnSeries.single (1 : ℤ) 1 := by
  let : FiniteDimensional k w.ResidueField := w.finiteDimensional_residueField hK
  let t : w.integers := ⟨π, w.mem_integers_iff_ord_nonneg.mpr (by simp [hπ])⟩
  obtain ⟨φ, ht, hord⟩ := PlaceChart.Data.exists_normalized_chart (k := k) (R := w.integers)
    w.ord w.ord_zero (fun ha hb ↦ w.ord_mul ha hb)
    (fun x ↦ w.mem_integers_iff_ord_nonneg.mp x.property)
    (fun hx ↦ w.isUnit_iff_ord_eq_zero (fun e ↦ hx (Subtype.ext e)))
    t hπ (w.ord_zpow π)
  exact ⟨φ, hord, ht⟩

/-- Every place has an order-one parameter and a chart normalized at that parameter. -/
theorem exists_uniformizer_chart (hK : TauCeti.IsFunctionField k K) (w : TauCeti.Place k K) :
    ∃ π : K, w.ord π = 1 ∧ ∃ φ : K →ₐ[k] LaurentSeries k,
      (∀ x : K, (φ x).order = w.ord x) ∧ φ π = HahnSeries.single (1 : ℤ) 1 := by
  obtain ⟨π, hπ⟩ := w.ord_surjective 1
  exact ⟨π, hπ, exists_normalized_chart hK w π hπ⟩

end Erdos104.TCPlaceChart
