import Submission.Lower.Geometry
import Submission.Lower.Generic.AlgebraicCard

/-!
# Transcendental points in an infinite constructible fiber

Project to one coordinate using the completed uniform Chevalley theorem. An
infinite constructible subset of the line has a chart whose equations vanish
identically and whose inequation does not. Every transcendental element over
the parameter field realizes that chart. Thus no Noether normalization or
successive extension tower is needed.
-/

noncomputable section

namespace Submission.Lower.Generic

open MvPolynomial
open Submission.Lower.Geometry Submission.Lower.Geometry.Presentation

section Line

variable {k E K P : Type*} [CommRing k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]

/-- Specializing the parameters first and then evaluating the remaining
coordinate agrees with simultaneous evaluation in an extension field. -/
theorem aeval_linePolynomial_tower (p : MvPolynomial (Option P) k)
    (a : P → E) (z : K) :
    Polynomial.aeval z (linePolynomial p a) =
      aeval (fun o => o.elim z (fun i => algebraMap E K (a i))) p := by
  let f : MvPolynomial (Option P) k →+* K :=
    (Polynomial.aeval z).toRingHom.comp
      ((Polynomial.mapRingHom (aeval a).toRingHom).comp (optionEquivLeft k P).toRingHom)
  have h : f = (aeval (fun o => o.elim z (fun i => algebraMap E K (a i)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa [f] using (IsScalarTower.algebraMap_apply k E K r).symm
    · intro i
      cases i <;> simp [f]
  exact DFunLike.congr_fun h p

/-- An infinite parameterized constructible line contains every element
transcendental over the field of its parameters. -/
theorem realize_line_of_infinite (S : Presentation k (Option P)) (a : P → E)
    (hinf : {z : K | S.Realize
      (fun o => o.elim z (fun i => algebraMap E K (a i)))}.Infinite)
    {z : K} (hz : Transcendental E z) :
    S.Realize (fun o => o.elim z (fun i => algebraMap E K (a i))) := by
  classical
  have heval (p : MvPolynomial (Option P) k) :
      aeval (fun o => o.elim z (fun i => algebraMap E K (a i))) p = 0 ↔
        linePolynomial p a = 0 := by
    rw [← aeval_linePolynomial_tower]
    exact (transcendental_iff_injective.mp hz).eq_iff' (by simp)
  by_contra h
  apply hinf
  have hcharts (C : S) :
      {t : K | aeval (fun o => o.elim t (fun i => algebraMap E K (a i))) C.val.f ≠ 0 ∧
        ∀ j, aeval (fun o => o.elim t (fun i => algebraMap E K (a i))) (C.val.g j) = 0}.Finite := by
    by_cases hf : linePolynomial C.val.f a = 0
    · have hempty :
          {t : K | aeval (fun o => o.elim t (fun i => algebraMap E K (a i))) C.val.f ≠ 0 ∧
            ∀ j, aeval (fun o => o.elim t (fun i => algebraMap E K (a i))) (C.val.g j) = 0} = ∅ := by
        ext t
        simp [← aeval_linePolynomial_tower, hf]
      rw [hempty]
      exact Set.finite_empty
    · have hg : ∃ j, linePolynomial (C.val.g j) a ≠ 0 := by
        by_contra! hg
        apply h
        exact (realize_iff S _).mpr ⟨C.val, C.property,
          (heval C.val.f).not.mpr hf, fun j => (heval _).mpr (hg j)⟩
      obtain ⟨j, hj⟩ := hg
      apply (Polynomial.rootSet_finite (linePolynomial (C.val.g j) a) K).subset
      intro t ht
      apply (Polynomial.mem_rootSet_of_ne hj).mpr
      rw [aeval_linePolynomial_tower]
      exact ht.2 j
  have hsub : {t : K | S.Realize
      (fun o => o.elim t (fun i => algebraMap E K (a i)))} ⊆
      ⋃ C : S, {t : K |
        aeval (fun o => o.elim t (fun i => algebraMap E K (a i))) C.val.f ≠ 0 ∧
        ∀ j, aeval (fun o => o.elim t (fun i => algebraMap E K (a i))) (C.val.g j) = 0} := by
    intro t ht
    obtain ⟨C, hC, hf, hg⟩ := (realize_iff S _).mp ht
    exact Set.mem_iUnion.mpr ⟨⟨C, hC⟩, hf, hg⟩
  exact (Set.finite_iUnion hcharts).subset hsub

end Line

section Fiber

variable {k K P X : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [Finite P] [Fintype X]

omit [Field K] [IsAlgClosed K] in
/-- An infinite set of finite tuples has an infinite coordinate image. -/
theorem exists_infinite_coordinate (s : Set (X → K)) (hs : s.Infinite) :
    ∃ i : X, ((fun x : X → K => x i) '' s).Infinite := by
  by_contra! h
  apply hs
  exact (Set.Finite.pi' h).subset (fun x hx i => ⟨x, hx, rfl⟩)

/-- Every infinite constructible fiber has a point with a coordinate
transcendental over any specified intermediate field containing its parameters,
provided the ambient field has a transcendental element over that field. -/
theorem exists_point_transcendental (S : Presentation k (P ⊕ X))
    (E : IntermediateField k K) (a : P → E)
    (hinf : (S.fiber (fun p => (a p : K))).Infinite)
    (hz : ∃ z : K, Transcendental E z) :
    ∃ x ∈ S.fiber (fun p => (a p : K)), ∃ i : X, Transcendental E (x i) := by
  obtain ⟨i, hi⟩ := exists_infinite_coordinate _ hinf
  obtain ⟨z, hz⟩ := hz
  have hinf' : {z : K | (S.project (coordinateMap i)).Realize
      (fun o => o.elim z (fun p => (a p : K)))}.Infinite := by
    convert hi using 1
    ext z
    exact realize_coordinate_project S _ i z
  have hreal := realize_line_of_infinite (S.project (coordinateMap i)) a hinf' hz
  obtain ⟨x, hx, hxi⟩ := (realize_coordinate_project S _ i z).mp hreal
  refine ⟨x, hx, i, ?_⟩
  dsimp only at hxi
  rwa [hxi]

/-- In one algebraically closed ambient field of infinite transcendence degree,
an infinite fiber supplies arbitrarily many points with selected coordinates
independent jointly with the prescribed independent coefficient tuple. -/
theorem exists_independent_fiber_points {C : Type*} [Fintype C] [Fintype P]
    (S : Presentation k (P ⊕ X)) (a : P → K)
    (hinf : (S.fiber a).Infinite) (c : C → K) (hc : AlgebraicIndependent k c)
    (u : ℕ → K) (hu : AlgebraicIndependent k u) (n : ℕ) :
    ∃ (x : Fin n → X → K) (j : Fin n → X),
      (∀ i, x i ∈ S.fiber a) ∧
      AlgebraicIndependent k (Sum.elim c (fun i => x i (j i))) := by
  classical
  induction n with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    let q : C ⊕ Fin 0 → C := Sum.elim id Fin.elim0
    have hq : Function.Injective q := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl h
      · exact Fin.elim0 j
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    convert hc.comp q hq using 1
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact i.elim0
  | succ n ih =>
    obtain ⟨x, j, hx, hcx⟩ := ih
    let v : C ⊕ Fin n → K := Sum.elim c fun i => x i (j i)
    let y : P ⊕ (C ⊕ Fin n) → K := Sum.elim a v
    let E := IntermediateField.adjoin k (Set.range y)
    have ha (p : P) : a p ∈ E :=
      IntermediateField.subset_adjoin k _ ⟨Sum.inl p, rfl⟩
    let aE : P → E := fun p => ⟨a p, ha p⟩
    obtain ⟨z, hz, l, hl⟩ := exists_point_transcendental S E aE hinf
      (exists_transcendental_adjoin u hu y)
    have ht : Transcendental (Algebra.adjoin k (Set.range v)) (z l) :=
      transcendental_algebra_adjoin E v
        (fun i => IntermediateField.subset_adjoin k _ ⟨Sum.inr i, rfl⟩) hl
    refine ⟨Fin.cons z x, Fin.cons l j, ?_, ?_⟩
    · intro i
      induction i using Fin.cases
      · exact hz
      · exact hx _
    · convert independent_sum_cons c (fun i => x i (j i)) hcx ht using 1
      funext i
      cases i with
      | inl i => rfl
      | inr i => induction i using Fin.cases <;> rfl

end Fiber

end Submission.Lower.Generic
