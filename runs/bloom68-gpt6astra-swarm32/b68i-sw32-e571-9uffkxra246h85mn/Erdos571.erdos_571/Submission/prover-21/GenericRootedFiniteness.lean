import Submission.RootedIndependentCopies
import Submission.RootedCopyFiberFinite
import Submission.RootedCopyRank

/-!
# Finiteness of generic rooted-copy fibers

An infinite fiber supplies arbitrarily many copies whose one fixed nonroot
coordinate is jointly algebraically independent with the original coefficient
vector. A finite-family dimension bound therefore proves generic finiteness.
-/

noncomputable section

namespace Erdos571.GenericRootedFiniteness

open Filter RootedCopyGerms

universe uk uK uV uη uκ uM

/-- A finite-dimensional obstruction to independent rooted copies rules out an
infinite fixed-color fiber. The obstruction is needed only in fields of the
universe of the single ultrapower used in the proof. -/
theorem colorFiber_finite_of_independent_copies_impossible
    {k : Type uk} {K : Type uK} {V : Type uV} {η : Type uη}
    {κ : Type uκ} {M : Type uM}
    [Field k] [Field K] [Algebra k K] [Finite V] [Finite η] [Fintype M]
    (G : SimpleGraph V) (R : Set V) (mon : M → ((η ⊕ η) →₀ ℕ))
    (side : V → Bool) (c : κ × M → K) (r : RootCoord R η → K)
    (hc : AlgebraicIndependent k c) (n : ℕ)
    (hbound : ∀ (L : Type (max uV uη uK)) [Field L] [Algebra k L],
      ∀ (c' : κ × M → L) (r' : RootCoord R η → L)
        (x : Fin n → FreeCoord R η → L) (i : FreeCoord R η),
        (∀ j, x j ∈ colorFiber G R mon side c' r') →
        AlgebraicIndependent k (Sum.elim c' (fun j => x j i)) → False) :
    (colorFiber G R mon side c r).Finite := by
  classical
  by_contra hinfinite
  obtain ⟨U, hU⟩ := RootedIndependentCopies.exists_jointly_independent_copies
    G R mon side c r hc hinfinite (Fin n)
  let L := Germ (U : Filter (Fin n → colorFiber G R mon side c r)) K
  let : Algebra K L :=
    (GenericFiber.constantHom
      (U : Filter (Fin n → colorFiber G R mon side c r))).toAlgebra
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  obtain ⟨x, i, hx, _, hjoint⟩ := hU
  apply hbound L (algebraMap K L ∘ c) (algebraMap K L ∘ r) x i hx
  convert hjoint.comp (Equiv.sumComm (κ × M) (Fin n))
    (Equiv.sumComm (κ × M) (Fin n)).injective using 1
  · ext z
    cases z <;> rfl
  · rfl

open CoefficientRows

open scoped Classical in
/-- Balancedness and sufficiently large polynomial degree force every oriented
rooted-copy fiber with generic coefficients to be finite. -/
theorem colorFiber_finite
    {k K κ η V : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype κ] [Fintype η] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V)
    (hG : BalancedUnion.HasDensity (Fintype.card κ) (Fintype.card η)
      R.toFinset Finset.univ G.edgeFinset)
    (d : ℕ) [Fintype (MonomialIndex (η ⊕ η) d)]
    (hd : (Fintype.card η * R.toFinset.card + 1) * G.edgeFinset.card - 1 ≤ d)
    (side : V → Bool) (c : κ × MonomialIndex (η ⊕ η) d → K)
    (r : RootCoord R η → K) (hc : AlgebraicIndependent k c) :
    (colorFiber G R Subtype.val side c r).Finite := by
  classical
  apply colorFiber_finite_of_independent_copies_impossible
    G R Subtype.val side c r hc (Fintype.card η * R.toFinset.card + 1)
  intro L _ _ c' r' x i hx hind
  have h := RootedCopyRank.card_independent_copies_le_roots
    G R side d c' r' x hx hG (by simpa only [Fintype.card_fin] using hd) i hind
  simp only [Fintype.card_fin] at h
  omega

open scoped Classical in
/-- There are only finitely many rooted copies for generic coefficients, allowing
all Boolean orientations of the fixed source graph. -/
theorem copyFiber_finite
    {k K κ η V : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype κ] [Fintype η] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V)
    (hG : BalancedUnion.HasDensity (Fintype.card κ) (Fintype.card η)
      R.toFinset Finset.univ G.edgeFinset)
    (d : ℕ) [Fintype (MonomialIndex (η ⊕ η) d)]
    (hd : (Fintype.card η * R.toFinset.card + 1) * G.edgeFinset.card - 1 ≤ d)
    (c : κ × MonomialIndex (η ⊕ η) d → K)
    (r : RootCoord R η → K) (hc : AlgebraicIndependent k c) :
    (copyFiber G R Subtype.val c r).Finite := by
  apply copyFiber_finite_of_colorFiber_finite
  intro side
  exact colorFiber_finite G R hG d hd side c r hc

open scoped Classical in
/-- A single nonzero coefficient polynomial certifies a uniform rooted-copy
bound. The source need only satisfy the balanced-density inequalities. -/
theorem exists_rooted_copy_certificate
    {k K κ η V : Type*} [Field k] [Field K]
    [Fintype κ] [Fintype η] [Fintype V] [DecidableEq V]
    (φ : k →+* K) (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V)
    (hG : BalancedUnion.HasDensity (Fintype.card κ) (Fintype.card η)
      R.toFinset Finset.univ G.edgeFinset)
    (d : ℕ) [Fintype (MonomialIndex (η ⊕ η) d)]
    (hd : (Fintype.card η * R.toFinset.card + 1) * G.edgeFinset.card - 1 ≤ d) :
    ∃ P : MvPolynomial (κ × MonomialIndex (η ⊕ η) d) k, P ≠ 0 ∧ ∃ m : ℕ,
      ∀ c : κ × MonomialIndex (η ⊕ η) d → K, ∀ r : RootCoord R η → K,
        MvPolynomial.eval₂ φ c P ≠ 0 →
          ¬ Nonempty (Fin m ↪ copyFiber G R Subtype.val c r) := by
  apply RootedCopyGerms.exists_rooted_copy_certificate φ G R Subtype.val
  intro U
  let l : Filter (((κ × MonomialIndex (η ⊕ η) d) → K) × (RootCoord R η → K)) := U
  letI : Algebra k (Germ l K) :=
    ((UniformCertificate.constantHom (K := K) l).comp φ).toAlgebra
  intro hc
  exact copyFiber_finite G R hG d hd _ _ hc

end Erdos571.GenericRootedFiniteness
