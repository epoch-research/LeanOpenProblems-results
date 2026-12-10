import Submission.Proof.LayerWallResidue
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Transport the last specialization to a larger coefficient field

A valuation on an algebraic closure generally need not be discrete. Use an
actual dominating valuation subring, not an embedding of one residue field
back into the input field. -/
namespace Audit104.JetDeform
noncomputable section
open Audit104.Height Audit104.LocalDeriv Audit104.LayerWall
open IsLocalRing
variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L]

/-- A valuation subring upstairs whose local map factors the given inclusion
on the original DVR. The residue-field map is automatically injective. -/
structure OverPlace (P : Place K L) (j : L →+* Ω) where
  ring : ValuationSubring Ω
  lift : P.integers →+* ring
  factors : ∀ a, (lift a : Ω) = j a
  [localMap : IsLocalHom lift]

attribute [instance] OverPlace.localMap

theorem exists_overPlace (P : Place K L) (j : L →+* Ω) : Nonempty (OverPlace P j) := by
  let f := j.comp (SubringClass.subtype P.integers)
  obtain ⟨V,hV,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  exact ⟨⟨V,f.codRestrict V.toSubring hV,fun _ ↦ rfl⟩⟩

namespace OverPlace
variable {P : Place K L} {j : L →+* Ω} (W : OverPlace P j)

/-- The specified embedding of the old residue constants into the new residue field. -/
def includeResidue : K →+* ResidueField W.ring :=
  (ResidueField.map W.lift).comp (constResidue P)

/-- The valuation upstairs is nontrivial, even if the physical jet is stationary. -/
theorem nontrivial : ∃ x : Ω, x ≠ 0 ∧ W.ring.valuation x < 1 := by
  let π := uniformizer P
  have hπ := ord_uniformizer P
  have hn : π ≠ 0 := fun hz ↦ by change P.ord π = 1 at hπ; simp [hz] at hπ
  let a : P.integers := ⟨π,P.mem_integers_iff_ord_nonneg.mpr (by change 0 ≤ P.ord (uniformizer P); omega)⟩
  have ha : a ∈ maximalIdeal P.integers := (_root_.Valuation.mem_maximalIdeal_iff (v := P.valuation)).mpr
    ((P.valuation_lt_one_iff_ord_pos hn).mpr (by change 0 < P.ord (uniformizer P); omega))
  exact ⟨W.lift a,(W.factors a) ▸ (map_ne_zero j).mpr hn,
    (W.ring.valuation_lt_one_iff _).mp (map_nonunit _ _ ha)⟩

/-- Both old slots retain their actual readings under this extension of the
valuation. This works over arbitrary extensions, not just algebraic ones. -/
theorem reads {x : L} {a : K} (hx : Reads P x a) :
    ∃ z : W.ring, (z : Ω) = j x ∧ residue W.ring z = W.includeResidue a := by
  let z : P.integers := ⟨x,integral_of_reads P hx⟩
  let c : P.integers := ⟨algebraMap K L a,P.algebraMap_mem_integers a⟩
  have h : residue _ z = residue _ c := by
    rw [← sub_eq_zero, ← map_sub,residue_eq_zero_iff]
    exact (_root_.Valuation.mem_maximalIdeal_iff (v := P.valuation)).mpr hx
  exact ⟨W.lift z,W.factors z,congrArg (ResidueField.map W.lift) h⟩
end OverPlace
end
end Audit104.JetDeform
