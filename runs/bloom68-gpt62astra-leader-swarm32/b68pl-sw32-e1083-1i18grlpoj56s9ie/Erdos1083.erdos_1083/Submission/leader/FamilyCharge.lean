import Submission.ProjectedCharge
import Submission.AffineDegree

/-!
# Passing the ordinary isolated-family estimate to the projected rank theorem

The estimate on the intersection of a chosen family is used at a single scale.
No comparison with an intersection of unrelated dimensions is required.
-/

namespace Erdos1083.ProjectedCharge
open MvPolynomial Finset Hilbert BaseSupport WeightedDescent

variable {K σ ν τ υ A B : Type*} [Field K] [Fintype υ]
local notation "V" => MvPolynomial υ K

/-- The ordinary lower bound on an arbitrary finite same-dimensional subfamily.
The degree schedule allows degree-`L` equations. This is a predicate so a
normalization using, for example, `Fin`-indexed coordinates can be passed through
polynomial presentation equivalences. -/
def IsolatedFamilyLower (I : Ideal V) (L : ℕ) : Prop :=
  ∀ (U : Finset (Ideal V)) (r n : ℕ), (∀ q ∈ U, q ∈ I.minimalPrimes ∧ Affine.dim K q = r) →
    (∑ q ∈ U, Affine.degree q) * (n+r).choose r ≤
      Erdos1083.BezoutCut.hilb (⨅ q : U, q.val) (Fintype.card υ * L + n)

lemma hilb_anti_left {I J : Ideal V} (h : I ≤ J) (T : ℕ) : BezoutCut.hilb J T ≤ BezoutCut.hilb I T := by
  apply imageHilbert_le_of_ker_le (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K J)
  intro f _ hf
  exact (Ideal.Quotient.eq_zero_iff_mem).2 (h ((Ideal.Quotient.eq_zero_iff_mem).1 hf))

variable [CommRing A] [Algebra K A] [IsNoetherianRing A]
variable (κ : A →ₐ[K] MvPolynomial σ K) (γ : Geometry κ) {j : MvPolynomial υ K →ₐ[K] A}
variable (cy : Cylinder κ γ j)

/-- Select every visible minimal component at the required dimension. The price
`C` in the base-support argument can be taken to be `d+1` exactly. -/
theorem fiberEstimate_of_familyLower (hdim : cy.dim = Affine.dim K) (hdeg : cy.deg = Affine.degree)
    (I : Ideal V) (D : ℕ) (h : IsolatedFamilyLower I D) : FiberEstimate κ γ cy I (Fintype.card υ + 1) D := by
  classical
  intro r _
  let U := (components I).filter fun P => cy.dim P = r
  have hu (q) (hq : q ∈ U) : q ∈ I.minimalPrimes ∧ Affine.dim K q = r :=
    ⟨(mem_components I q).1 (mem_filter.1 hq).1,hdim ▸ (mem_filter.1 hq).2⟩
  have hh := h U r D hu
  have hle : I ≤ ⨅ q : U, q.val := le_iInf fun q => (hu _ q.property).1.le
  change (∑ q ∈ U, cy.deg q) * (D+r).choose r ≤ BezoutCut.hilb I ((Fintype.card υ+1)*D)
  rw [hdeg, Nat.add_one_mul]
  exact hh.trans (hilb_anti_left hle _)

/-- Kernel comparisons with a degree-bounded system are justified by an actual
finite set of ordinary generators, as expected by the generic slice theorem. -/
theorem familyLower_of_presentation [CommRing B] [Algebra K B]
    (φ : V →ₐ[K] B) (D : ℕ)
    (fam : ∀ T : Finset V, (∀ f ∈ T, f.totalDegree ≤ D) →
      IsolatedFamilyLower (Ideal.span (T : Set V)) D) : IsolatedFamilyLower (baseIdeal φ D) D := by
  obtain ⟨T,hT,heq⟩ := baseIdeal_generators φ D
  rw [heq]
  exact fam T (fun f hf => (hT f hf).1)

end Erdos1083.ProjectedCharge
