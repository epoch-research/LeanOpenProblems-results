import Submission.LowerTrdegGeneric
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Independent generic points from an infinite coordinate projection

A purely algebraic generic-point construction. If a family of points over a
field has an infinite image in one coordinate, then arbitrarily many formal
copies can be placed simultaneously in one field extension with those
coordinates algebraically independent. Every polynomial relation true on the
original family is preserved in every new copy.

The construction takes a prime quotient of the polynomial ring on all copies.
It does not require the source field to be algebraically closed and does not
use a point-counting theorem.
-/

open Set MvPolynomial

namespace E571LowerTrdeg

variable {K σ ι : Type*} [Field K]

/-- All coordinate arrays whose individual copies lie in the given family. -/
def copyPointSet (S : Set (σ → K)) : Set ((ι × σ) → K) :=
  {x | ∀ i, (fun j => x (i, j)) ∈ S}

/-- The selected coordinate of every formal copy. -/
def testIndex (j : σ) : ι → ι × σ := fun i => (i, j)

/-- A prime ideal encoding all polynomial relations of the original family,
while retaining the selected copy coordinates as a genuinely independent
family. There are no finiteness assumptions on the index types or on the
polynomial relations. -/
theorem exists_generic_point_prime (S : Set (σ → K)) (j : σ)
    (hinf : ((fun x : σ → K => x j) '' S).Infinite) :
    ∃ P : Ideal (MvPolynomial (ι × σ) K), P.IsPrime ∧
      (∀ (i : ι) (p : MvPolynomial σ K),
        (∀ x ∈ S, MvPolynomial.eval x p = 0) →
          MvPolynomial.rename (Prod.mk i) p ∈ P) ∧
      (∀ p : MvPolynomial ι K,
        MvPolynomial.rename (testIndex j) p ∈ P → p = 0) := by
  classical
  let S' : Set ((ι × σ) → K) := copyPointSet S
  let J : Ideal (MvPolynomial (ι × σ) K) := MvPolynomial.vanishingIdeal K S'
  let ρ : MvPolynomial ι K →+* MvPolynomial (ι × σ) K :=
    (MvPolynomial.rename (testIndex j)).toRingHom
  have hJ : J.comap ρ ≤ ⊥ := by
    intro p hp
    change p = 0
    apply MvPolynomial.funext_set (fun _ : ι => (fun x : σ → K => x j) '' S)
      (fun _ => hinf)
    intro t ht
    have he : ∀ i : ι, ∃ x : σ → K, x ∈ S ∧ x j = t i := by
      intro i
      obtain ⟨x, hx, heq⟩ := ht i (by simp)
      exact ⟨x, hx, heq⟩
    choose x hx hxt using he
    let y : (ι × σ) → K := fun a => x a.1 a.2
    have hy : y ∈ S' := by
      intro i
      exact hx i
    have hvan : MvPolynomial.aeval y (MvPolynomial.rename (testIndex j) p) = 0 :=
      hp y hy
    have hcoord : y ∘ testIndex j = t := by
      funext i
      exact hxt i
    rw [MvPolynomial.aeval_rename, hcoord] at hvan
    simpa using hvan
  obtain ⟨P, hJP, hprime, hzero⟩ :=
    Ideal.exists_ideal_comap_le_prime (⊥ : Ideal (MvPolynomial ι K)) J hJ
  refine ⟨P, hprime, ?_, ?_⟩
  · intro i p hp
    apply hJP
    intro y hy
    have hvan := hp (fun j => y (i, j)) (hy i)
    simpa [MvPolynomial.aeval_rename, Function.comp_def] using hvan
  · intro p hp
    exact hzero hp


/-- Evaluating renamed variables through an algebra homomorphism is the same
as evaluating at their images. -/
theorem aeval_rename_via_algHom {R A α β : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] (φ : MvPolynomial β R →ₐ[R] A)
    (f : α → β) (p : MvPolynomial α R) :
    MvPolynomial.aeval (fun i => φ (MvPolynomial.X (f i))) p =
      φ (MvPolynomial.rename f p) := by
  rw [MvPolynomial.rename_eq_aeval, MvPolynomial.comp_aeval_apply]
  rfl

universe u v w t z

/-- Simultaneous independent generic points in one field extension. Every
polynomial relation shared by the original family remains true in each copy;
the selected coordinates are algebraically independent over the entire
original field. The number of copies can be any cardinal, not just finite. -/
theorem exists_independent_generic_points
    (K : Type u) [Field K] {σ : Type v} (ι : Type w)
    (S : Set (σ → K)) (j : σ)
    (hinf : ((fun x : σ → K => x j) '' S).Infinite) :
    ∃ (L : Type (max u v w)) (hL : Field L),
      letI := hL
      ∃ (hAlg : Algebra K L),
        letI := hAlg
        ∃ x : ι → σ → L,
          AlgebraicIndependent K (fun i => x i j) ∧
          ∀ (i : ι) (p : MvPolynomial σ K),
            (∀ y ∈ S, MvPolynomial.eval y p = 0) →
              MvPolynomial.aeval (x i) p = 0 := by
  classical
  obtain ⟨P, hP, hrelations, hindependent⟩ :=
    exists_generic_point_prime (ι := ι) S j hinf
  let : P.IsPrime := hP
  let R := MvPolynomial (ι × σ) K
  let Q := R ⧸ P
  let L := FractionRing Q
  let φ : R →ₐ[K] L :=
    (IsScalarTower.toAlgHom K Q L).comp (Ideal.Quotient.mkₐ K P)
  let x : ι → σ → L := fun i j => φ (MvPolynomial.X (i, j))
  have hker {q : R} (hq : q ∈ P) : φ q = 0 := by
    change algebraMap Q L (Ideal.Quotient.mk P q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  refine ⟨L, inferInstance, inferInstance, x, ?_, ?_⟩
  · apply algebraicIndependent_iff.mpr
    intro p hp
    have hp' : φ (MvPolynomial.rename (testIndex j) p) = 0 := by
      change MvPolynomial.aeval (fun i => φ (MvPolynomial.X (testIndex j i))) p = 0 at hp
      exact (aeval_rename_via_algHom φ (testIndex j) p).symm.trans hp
    have hm : MvPolynomial.rename (testIndex j) p ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply IsFractionRing.injective Q L
      change algebraMap Q L (Ideal.Quotient.mk P (MvPolynomial.rename (testIndex j) p)) = 0 at hp'
      simpa using hp'
    exact hindependent p hm
  · intro i p hp
    change MvPolynomial.aeval (fun k => φ (MvPolynomial.X (Prod.mk i k))) p = 0
    rw [aeval_rename_via_algHom]
    exact hker (hrelations i p hp)


/-- In a finite-dimensional coordinate space, an infinite set has an infinite
image under some coordinate projection. -/
theorem exists_infinite_coordinate {A : Type*} {σ : Type*} [Finite σ]
    (S : Set (σ → A)) (hinf : S.Infinite) :
    ∃ j : σ, ((fun x : σ → A => x j) '' S).Infinite := by
  classical
  by_contra h
  push Not at h
  apply hinf
  apply Set.forall_finite_image_eval_iff.mp
  exact h

/-- Generic-coordinate lifting for an existential polynomial system. If its
visible solution set is infinite, then for any index type of copies there is a
single field extension with a solution for each index, with one common
visible coordinate algebraically independent across the copies. Auxiliary
coordinates may have arbitrary cardinality, as may the equation family.

This proves the generic-coordinate step without assuming algebraic closure:
the lifted field may be larger than an algebraic closure of a rational
function field, which is sufficient for the transcendence obstruction. -/
theorem exists_independent_polynomial_solutions
    (K : Type u) [Field K] {X : Type v} [Finite X] {Y : Type w}
    (ι : Type t) (E : Type z)
    (g : E → MvPolynomial (X ⊕ Y) K)
    (hinf : {x : X → K | ∃ y : Y → K,
      ∀ e, MvPolynomial.eval (Sum.elim x y) (g e) = 0}.Infinite) :
    ∃ (j : X) (L : Type (max u v w t)) (hL : Field L),
      letI := hL
      ∃ (hAlg : Algebra K L),
        letI := hAlg
        ∃ (x : ι → X → L) (y : ι → Y → L),
          AlgebraicIndependent K (fun i => x i j) ∧
          ∀ i e, MvPolynomial.aeval (Sum.elim (x i) (y i)) (g e) = 0 := by
  classical
  let C : Set (X → K) := {x | ∃ y : Y → K,
    ∀ e, MvPolynomial.eval (Sum.elim x y) (g e) = 0}
  let S : Set ((X ⊕ Y) → K) := {z | ∀ e, MvPolynomial.eval z (g e) = 0}
  obtain ⟨j, hj⟩ := exists_infinite_coordinate C hinf
  have hsub : ((fun x : X → K => x j) '' C) ⊆
      ((fun z : (X ⊕ Y) → K => z (Sum.inl j)) '' S) := by
    rintro _ ⟨x, ⟨y, hy⟩, rfl⟩
    exact ⟨Sum.elim x y, hy, rfl⟩
  have hinf' := hj.mono hsub
  obtain ⟨L, hL, hAlg, q, hq, hrel⟩ :=
    exists_independent_generic_points K ι S (Sum.inl j) hinf'
  let : Field L := hL
  let : Algebra K L := hAlg
  refine ⟨j, L, hL, hAlg, (fun i k => q i (Sum.inl k)),
    (fun i k => q i (Sum.inr k)), hq, ?_⟩
  intro i e
  have h := hrel i (g e) (fun z hz => hz e)
  have heq : Sum.elim (fun k => q i (Sum.inl k)) (fun k => q i (Sum.inr k)) = q i := by
    funext k
    cases k <;> rfl
  rw [heq]
  exact h

#print axioms exists_independent_generic_points
#print axioms exists_independent_polynomial_solutions

#print axioms exists_generic_point_prime

end E571LowerTrdeg
