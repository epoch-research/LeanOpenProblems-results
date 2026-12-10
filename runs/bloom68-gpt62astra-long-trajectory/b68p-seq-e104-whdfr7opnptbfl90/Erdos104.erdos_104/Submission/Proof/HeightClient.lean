import Submission.Proof.Height
import Submission.Proof.PoleLayers
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Clients of the scalar height API

The first client uses a finite, not necessarily Galois, extension of `ℂ(X)`.
The second supplies the numerical/label part of the existing `PoleLayer.Model`.
The follow nominations, mixedness and local follow inequality are actual remaining
**geometric** inputs; no height identity or equivalence relation is a client premise.
-/

namespace Audit104.HeightClient
open Audit104.Height Audit104.PoleLayer
noncomputable section
open scoped Classical

section FunctionField
variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
  [t : IsScalarTower ℂ (RatFunc ℂ) F] [hF : FunctionField ℂ F]
include t hF

theorem curve_contact {f g : F} (h : f ≠ g) :
    ∑ᶠ v : Place ℂ F, v.contact f g = height ℂ f + height ℂ g := sum_contact ℂ h

theorem actual_finite_sum (A : Finset F) :
    ∃ S : Finset (Place ℂ F), (∀ f ∈ A, ∑ v ∈ S, v.pole f = height ℂ f) ∧
      ∀ f ∈ A, ∀ g ∈ A, f ≠ g → ∑ v ∈ S, v.contact f g = height ℂ f + height ℂ g := by
  obtain ⟨s, hx, hy⟩ := exists_common_support ℂ A A
  refine ⟨s, fun f hf ↦ (finsum_eq_sum_of_support_subset _ (hx f hf)).symm, ?_⟩
  intro f hf g hg hne
  exact (finsum_eq_sum_of_support_subset _ (hy f hf g hg)).symm.trans (curve_contact hne)

end FunctionField

/-- Degree and contact are unnormalized: the rational parameter has exactly one zero
and one pole *counted with order*. Its total contact with zero is one. -/
theorem rational_example : height ℂ (RatFunc.X : RatFunc ℂ) = 1 ∧
    (∑ᶠ v : Place ℂ (RatFunc ℂ), v.contact RatFunc.X 0) = 1 := by
  have h : height ℂ (RatFunc.X : RatFunc ℂ) = 1 := by
    rw [height_eq_finrank ℂ RatFunc.transcendental_X, RatFunc.adjoin_X, IntermediateField.finrank_top]
  refine ⟨h, ?_⟩
  rw [sum_contact ℂ RatFunc.X_ne_zero, h]
  simp [height]

section Layer
variable {k F Pin E : Type*} [Field k] [Field F] [Algebra k F]
variable (T : Table Pin E) (S : Finset (Place k F)) (x y : Pin → F)
  (sep : Set.InjOn y ↑T.ends)
  (order : S → E → Pin → ℤ) (follow : E → Finset S)
  (hmix : ∀ e v, v ∈ follow e → T.Mixed order v e)
  (hfollow : ∀ e v, v ∈ follow e →
    (v : Place k F).pole (x (T.p e)) ≤ (v : Place k F).contact (y (T.q e)) (y (T.r e)))

/-- Exact positive-depth labels in the existing, non-dependent layer model. The labels
are not assumed to exist and are not the physical pins. -/
def scalarModel : Model T S (Set F) where
  pole v p := v.1.pole (x p)
  contact v i j := v.1.contact (y i) (y j)
  label l p := l.1.1.classKey (l.2 / 2 + 1) (y p)
  label_spec l _i hi _j hj hne := l.1.1.classKey_eq_iff_tick l.2 (fun h ↦ hne (sep hi hj h))
  order := order
  follow := follow
  follow_mixed := hmix
  follow_contact := hfollow

/-- Any finite place list has the desired capacities from just the individual scalar
height caps. For an exact list of all contributing places, use `exists_common_support`. -/
theorem layerCaps [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F] {H : ℝ}
    (hx : ∀ i ∈ T.hubs, (height k (x i) : ℝ) ≤ H) (hy : ∀ i ∈ T.ends, (height k (y i) : ℝ) ≤ H) :
    (scalarModel T S x y sep order follow hmix hfollow).HeightCaps H := by
  constructor
  · intro p hp
    change ((∑ v : S, v.1.pole (x p) : ℕ) : ℝ) ≤ H
    rw [Finset.sum_coe_sort S (fun v : Place k F ↦ v.pole (x p))]
    exact (Nat.cast_le.mpr (sum_pole_le_height k S _)).trans (hx _ hp)
  · intro ij hij
    obtain ⟨hi, hj, hn⟩ := Finset.mem_offDiag.mp hij
    change ((∑ v : S, v.1.contact (y ij.1) (y ij.2) : ℕ) : ℝ) ≤ 2 * H
    rw [Finset.sum_coe_sort S (fun v : Place k F ↦ v.contact (y ij.1) (y ij.2))]
    have h := sum_contact_le k S (fun he ↦ hn (sep hi hj he))
    calc
      _ ≤ ((height k (y ij.1) + height k (y ij.2) : ℕ) : ℝ) := Nat.cast_le.mpr h
      _ ≤ 2 * H := by rw [Nat.cast_add]; linarith [hy _ hi, hy _ hj]

end Layer
end
end Audit104.HeightClient
