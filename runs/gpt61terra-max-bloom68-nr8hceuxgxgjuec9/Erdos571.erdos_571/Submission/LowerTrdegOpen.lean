import Submission.LowerTrdegLift

/-!
# Independent generic points in open polynomial loci

Finite disjunctions of polynomial nonvanishing conditions are encoded by
linear-combination certificates. This gives the geometric lifting needed for
injective copies, without assuming that the original field is algebraically
closed and without using Nullstellensatz.
-/

open Set MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

/-- A finite nonzero vector over a field has a linear functional taking value
one. -/
theorem exists_linear_combination_one {K B : Type*} [Field K] [Fintype B]
    (a : B → K) (ha : ∃ k, a k ≠ 0) :
    ∃ weight : B → K, ∑ k, weight k * a k = 1 := by
  classical
  obtain ⟨k, hk⟩ := ha
  refine ⟨fun i => if i = k then (a k)⁻¹ else 0, ?_⟩
  simp [ite_mul, hk]

universe u v w t z

/-- Independent generic points preserving *all* polynomial identities of an
arbitrary infinite set and any given family of finite vector-nonvanishing
conditions. The family of conditions and the number of desired points may be
infinite. The original field and the constructed extension are arbitrary
fields. -/
theorem exists_independent_points_preserving_open_relations
    (K : Type u) [Field K] {X : Type v} [Finite X]
    (ι : Type w) (D : Type t) (B : Type z) [Fintype B]
    (S : Set (X → K)) (p : D → B → MvPolynomial X K)
    (hinf : S.Infinite)
    (hnonzero : ∀ x ∈ S, ∀ d, ∃ k, MvPolynomial.eval x (p d k) ≠ 0) :
    ∃ (j : X) (L : Type (max u v w t z)) (hL : Field L),
      letI := hL
      ∃ (hAlg : Algebra K L),
        letI := hAlg
        ∃ x : ι → X → L,
          ((fun y : X → K => y j) '' S).Infinite ∧
          AlgebraicIndependent K (fun i => x i j) ∧
          (∀ i (q : MvPolynomial X K),
            (∀ y ∈ S, MvPolynomial.eval y q = 0) → MvPolynomial.aeval (x i) q = 0) ∧
          (∀ i d, ∃ k, MvPolynomial.aeval (x i) (p d k) ≠ 0) := by
  classical
  let S' : Set ((X ⊕ (D × B)) → K) := {z |
    (fun k => z (Sum.inl k)) ∈ S ∧
    ∀ d, ∑ k, z (Sum.inr (d, k)) *
      MvPolynomial.eval (fun x => z (Sum.inl x)) (p d k) = 1}
  have hext : ∀ x ∈ S, ∃ z ∈ S', ∀ k, z (Sum.inl k) = x k := by
    intro x hx
    have hweight : ∀ d, ∃ weight : B → K,
        ∑ k, weight k * MvPolynomial.eval x (p d k) = 1 := by
      intro d
      exact exists_linear_combination_one _ (hnonzero x hx d)
    choose weight hweight using hweight
    refine ⟨Sum.elim x (fun dk => weight dk.1 dk.2), ⟨hx, ?_⟩, ?_⟩
    · intro d
      exact hweight d
    · intro k
      rfl
  obtain ⟨j, hj⟩ := exists_infinite_coordinate S hinf
  have hsub : ((fun x : X → K => x j) '' S) ⊆
      ((fun z : (X ⊕ (D × B)) → K => z (Sum.inl j)) '' S') := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzcoord⟩ := hext x hx
    exact ⟨z, hz, hzcoord j⟩
  obtain ⟨L, hL, hAlg, q, hq, hrel⟩ :=
    exists_independent_generic_points K ι S' (Sum.inl j) (hj.mono hsub)
  let : Field L := hL
  let : Algebra K L := hAlg
  let x : ι → X → L := fun i k => q i (Sum.inl k)
  refine ⟨j, L, hL, hAlg, x, hj, hq, ?_, ?_⟩
  · intro i r hr
    have hvan : ∀ z ∈ S', MvPolynomial.eval z (MvPolynomial.rename Sum.inl r) = 0 := by
      intro z hz
      rw [MvPolynomial.eval_rename]
      exact hr _ hz.1
    have h := hrel i (MvPolynomial.rename Sum.inl r) hvan
    rw [MvPolynomial.aeval_rename] at h
    exact h
  · intro i d
    let r : MvPolynomial (X ⊕ (D × B)) K :=
      (∑ k, MvPolynomial.X (Sum.inr (d, k)) * MvPolynomial.rename Sum.inl (p d k)) - 1
    have hvan : ∀ z ∈ S', MvPolynomial.eval z r = 0 := by
      intro z hz
      simp only [r, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_rename, map_one, sub_eq_zero]
      exact hz.2 d
    have h := hrel i r hvan
    have hsum : (∑ k, q i (Sum.inr (d, k)) * MvPolynomial.aeval (x i) (p d k)) = 1 := by
      simpa only [r, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_rename, map_one, sub_eq_zero, x, Function.comp_def] using h
    by_contra hn
    push Not at hn
    have hz : (∑ k, q i (Sum.inr (d, k)) * MvPolynomial.aeval (x i) (p d k)) = 0 := by
      simp [hn]
    exact one_ne_zero (hsum.symm.trans hz)

#print axioms exists_linear_combination_one
#print axioms exists_independent_points_preserving_open_relations

end E571LowerTrdeg
