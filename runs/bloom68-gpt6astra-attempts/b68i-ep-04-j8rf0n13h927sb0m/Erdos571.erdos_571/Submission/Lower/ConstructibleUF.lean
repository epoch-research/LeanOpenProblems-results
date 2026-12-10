import Submission.Lower.ConstructibleUnary

/-!
# UF: uniform boundedness of finite geometric fibers

The bound is a product of fixed unary degree bounds obtained from universal Chevalley
projections.  It is independent of the field and of the parameter tuple. No assertion about
finite-field rational-point cardinalities is made: the field in the theorem is algebraically
closed. In fact the proof works in every characteristic, and therefore implies the requested
characteristic-zero theorem.
-/

noncomputable section

namespace Erdos571LowerAudit

open scoped BigOperators

universe u v

/-- A finite set of tuples injects into the product of its coordinate images. -/
theorem ncard_le_prod_coordinate_images {ι K : Type*} [Fintype ι]
    (S : Set (ι → K)) (hS : S.Finite) :
    S.ncard ≤ ∏ i, ((fun z : ι → K => z i) '' S).ncard := by
  classical
  let A : ι → Finset K := fun i => (hS.image (fun z => z i)).toFinset
  have hsub : hS.toFinset ⊆ Fintype.piFinset A := by
    intro z hz
    have hzS : z ∈ S := by simpa using hz
    simp only [Fintype.mem_piFinset, A, Set.Finite.mem_toFinset]
    exact fun i => ⟨z, hzS, rfl⟩
  calc
    S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    _ ≤ (Fintype.piFinset A).card := Finset.card_le_card hsub
    _ = ∏ i, (A i).card := Fintype.card_piFinset _
    _ = ∏ i, ((fun z : ι → K => z i) '' S).ncard := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Set.ncard_eq_toFinset_card _ (hS.image (fun z => z i))).symm

/-- An infinite set of finite-coordinate tuples has an infinite coordinate image. -/
theorem exists_infinite_coordinate_image {ι K : Type*} [Finite ι]
    (S : Set (ι → K)) (hS : S.Infinite) :
    ∃ i, ((fun z : ι → K => z i) '' S).Infinite := by
  classical
  by_contra hn
  push Not at hn
  apply hS
  apply (Set.Finite.pi hn).subset
  intro z hz i _
  exact ⟨z, hz, rfl⟩

namespace PolynomialConstructible

variable {R α β : Type*} [CommRing R] [Finite α] [Fintype β]

/-- A fixed integer determined only by the universal constructible family. Empty products
are one, so families with no witness coordinates are covered without a special exception. -/
def finiteFiberBound (S : PolynomialConstructible R (α ⊕ β)) : ℕ :=
  ∏ i, (S.coordinateProjection i).unaryBound

/-- **UF**, in its field-uniform form. Finiteness refers to the geometric fiber, not to
rational points over a finite field. -/
theorem finiteFiber_ncard_le {K : Type*} [Field K] [IsAlgClosed K]
    (S : PolynomialConstructible R (α ⊕ β)) (φ : R →+* K) (t : α → K)
    (hfinite : (S.fiber φ t).Finite) :
    (S.fiber φ t).ncard ≤ S.finiteFiberBound := by
  classical
  apply (ncard_le_prod_coordinate_images (S.fiber φ t) hfinite).trans
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  have heq : (fun z : β → K => z i) '' S.fiber φ t =
      (S.coordinateProjection i).unaryFiber φ t := by
    ext x
    simp [unaryFiber]
  rw [heq]
  exact unaryFiber_ncard_le _ _ _ (heq ▸ hfinite.image (fun z => z i))

/-- One constant works simultaneously for all algebraically closed fields in a universe,
all coefficient homomorphisms, and all parameter tuples. -/
theorem uniform_finite_geometric_fibers (S : PolynomialConstructible R (α ⊕ β)) :
    ∃ C : ℕ, ∀ (K : Type v) [Field K] [IsAlgClosed K]
      (φ : R →+* K) (t : α → K),
      (S.fiber φ t).Finite → (S.fiber φ t).ncard ≤ C := by
  exact ⟨S.finiteFiberBound, fun _ _ _ φ t hf => S.finiteFiber_ncard_le φ t hf⟩

end PolynomialConstructible

/-- The characteristic-zero integer-polynomial version of UF, with affine coordinates. -/
theorem integer_uniform_finite_geometric_fibers {h n : ℕ}
    (S : PolynomialConstructible ℤ (Fin h ⊕ Fin n)) :
    ∃ C : ℕ, ∀ (K : Type v) [Field K] [IsAlgClosed K] [CharZero K] (t : Fin h → K),
      (S.fiber (Int.castRingHom K) t).Finite →
        (S.fiber (Int.castRingHom K) t).ncard ≤ C := by
  exact ⟨S.finiteFiberBound, fun _ _ _ _ t hf => S.finiteFiber_ncard_le _ t hf⟩

end Erdos571LowerAudit
