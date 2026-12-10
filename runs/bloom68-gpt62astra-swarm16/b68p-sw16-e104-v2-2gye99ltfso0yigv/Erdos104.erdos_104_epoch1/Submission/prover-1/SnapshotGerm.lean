import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.FilterProduct
import Submission.SecondSnapshot

/-! Polynomial IVT transfers to an ultrapower without a model-theory setup:
a polynomial has finitely many coefficients and we can lift it to a polynomial of
representative functions. Choose a root on each good fiber. -/

open Filter Set Polynomial

namespace Erdos104.Snapshot

/-- A sign-changing polynomial on an ultrapower has a root strictly between its endpoints. -/
instance germPolynomialIVT {ι R : Type*} (u : Ultrafilter ι) [Field R] [LinearOrder R]
    [PolynomialIVT R] : PolynomialIVT (Germ (u : Filter ι) R) where
  exists_root p a b := by
    let π := Germ.coeRingHom (R := R) (u : Filter ι)
    obtain ⟨P, rfl⟩ := Polynomial.map_surjective π (fun x ↦ Quotient.exists_rep x) p
    induction a, b using Germ.inductionOn₂ with
    | h a b =>
      intro hab hs
      change (P.map π).eval (π a) * (P.map π).eval (π b) < 0 at hs
      rw [eval_map_apply, eval_map_apply, ← map_mul] at hs
      have hs' : ∀ᶠ j in (u : Filter ι), (P.eval a) j * (P.eval b) j < 0 := Germ.coe_lt.mp hs
      let Q := fun j : ι ↦ P.map (Pi.evalRingHom (fun _ : ι ↦ R) j)
      have hQ (c : ι → R) (j : ι) : (Q j).eval (c j) = (P.eval c) j :=
        eval_map_apply (Pi.evalRingHom (fun _ : ι ↦ R) j) c
      have hex : ∀ᶠ j in (u : Filter ι), ∃ z ∈ Ioo (a j) (b j), (Q j).eval z = 0 := by
        filter_upwards [Germ.coe_lt.mp hab, hs'] with j hj hsj
        exact PolynomialIVT.exists_root (Q j) hj (by rwa [hQ, hQ])
      obtain ⟨c, hc⟩ := Filter.skolem.mp hex
      refine ⟨π c, ⟨Germ.coe_lt.mpr (hc.mono fun _ h ↦ h.1.1),
        Germ.coe_lt.mpr (hc.mono fun _ h ↦ h.1.2)⟩, ?_⟩
      rw [eval_map_apply]
      exact Germ.coe_eq.mpr (hc.mono fun j h ↦ (hQ c j).symm.trans h.2)

/-- The injection of constants gives uncountability, even for a principal ultrafilter. -/
instance uncountable_germ {ι R : Type*} (l : Filter ι) [l.NeBot] [Uncountable R] :
    Uncountable (Germ l R) :=
  (show Function.Injective (Germ.const (l := l) (β := R)) from fun _ _ h ↦ Germ.const_inj.mp h).uncountable

section Real

open IntermediateField
variable {ι : Type*} (u : Ultrafilter ι)
local notation "U" => Germ (u : Filter ι) ℝ

/-- The full construction in a real ultrapower. Apart from countability and field-extension data,
there are no additional hypotheses on the ambient field: uncountability and IVT hold here. -/
theorem exists_germ_snapshot (B : Subfield U) [Countable B] (L : IntermediateField B U)
    {t : U} (ht : Transcendental B t) (htL : t ∈ L)
    [FiniteDimensional B⟮t⟯ (IntermediateField.extendScalars (adjoin_simple_le_iff.mpr htL))]
    (F : Subfield U) [Countable F] {S : Set U} (hS : S.Countable) {a b : U} (hI : t ∈ Ioo a b) :
    ∃ σ : L →ₐ[B] U, let s := σ ⟨t, htL⟩
      s ∈ Ioo a b ∧ s ≠ t ∧ s ∉ S ∧ Transcendental F s :=
  exists_snapshot_intermediate_avoiding L ht htL F hS hI

end Real
end Erdos104.Snapshot
