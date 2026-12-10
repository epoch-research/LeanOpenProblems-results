import FormalConjecturesUtil

/-! Finite-field certificate avoidance via Schwartz–Zippel. -/

namespace Erdos571.Certificate

open MvPolynomial Finset
open scoped ENNReal NNRat

open scoped Classical in
/-- Counting-form Schwartz–Zippel for an arbitrary finite type of variables. -/
theorem zero_fraction_le {σ K : Type*} [Fintype σ] [Field K] [Fintype K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) :
    (Fintype.card {x : σ → K // eval x p = 0} : ℚ≥0) /
        Fintype.card K ^ Fintype.card σ ≤ p.totalDegree / Fintype.card K := by
  classical
  let e := Fintype.equivFin σ
  let q : MvPolynomial (Fin (Fintype.card σ)) K := renameEquiv K e p
  have hq : q ≠ 0 := by
    dsimp [q]
    exact (renameEquiv K e).injective.ne (by simpa using hp)
  let E : (σ → K) ≃ (Fin (Fintype.card σ) → K) := Equiv.arrowCongr e (Equiv.refl K)
  have heval (x : σ → K) : eval (E x) q = eval x p := by
    simp [q, E, renameEquiv_apply, eval_rename, Function.comp_def]
  have hcard : Fintype.card {x : σ → K // eval x p = 0} =
      Fintype.card {x : Fin (Fintype.card σ) → K // eval x q = 0} :=
    Fintype.card_congr (E.subtypeEquiv (fun x => by rw [heval]))
  rw [hcard]
  have h := MvPolynomial.schwartz_zippel_totalDegree hq (univ : Finset K)
  have hdeg : q.totalDegree = p.totalDegree := totalDegree_renameEquiv e p
  rw [hdeg] at h
  simpa [Fintype.card_subtype] using h

open scoped Classical in
/-- Uniform random coefficient tuples miss the zero set of a nonzero certificate
except with probability at most its total degree divided by the field size. -/
theorem uniform_zero_probability_le {σ K : Type*} [Fintype σ] [Field K] [Fintype K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) :
    (PMF.uniformOfFintype (σ → K)).toOuterMeasure {x | eval x p = 0} ≤
      (p.totalDegree : ENNReal) / Fintype.card K := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Fintype.card_fun]
  have h := zero_fraction_le p hp
  have hnn : (Fintype.card {x : σ → K // eval x p = 0} : NNReal) /
      Fintype.card K ^ Fintype.card σ ≤ (p.totalDegree : NNReal) / Fintype.card K := by
    have h' := (NNRat.cast_le (K := NNReal)).mpr h
    simpa only [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast] using h'
  have hq : (Fintype.card K : NNReal) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := K))
  have he := ENNReal.coe_le_coe.mpr hnn
  simpa only [ENNReal.coe_div (pow_ne_zero _ hq), ENNReal.coe_div hq,
    ENNReal.coe_natCast, ENNReal.coe_pow, Fintype.card_subtype, Nat.cast_pow, Set.mem_ofPred_eq] using he

/-- Injective coefficient extension preserves total degree. -/
theorem totalDegree_map_eq {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p hf]

open scoped Classical in
/-- A certificate over a ground field remains a useful certificate in every finite
extension field. -/
theorem uniform_mapped_zero_probability_le {σ k K : Type*}
    [Fintype σ] [Field k] [Field K] [Fintype K] [Algebra k K]
    (p : MvPolynomial σ k) (hp : p ≠ 0) :
    (PMF.uniformOfFintype (σ → K)).toOuterMeasure
        {x | eval₂ (algebraMap k K) x p = 0} ≤
      (p.totalDegree : ENNReal) / Fintype.card K := by
  have hi := (algebraMap k K).injective
  have hmap : MvPolynomial.map (algebraMap k K) p ≠ 0 := by
    intro h
    exact hp ((MvPolynomial.map_injective _ hi) (by simpa using h))
  have h := uniform_zero_probability_le (MvPolynomial.map (algebraMap k K) p) hmap
  simpa only [eval_map, totalDegree_map_eq _ hi] using h

/-- If two bad events have total probability below one, some outcome avoids both. -/
theorem exists_avoiding_two_events {Ω : Type*} (μ : PMF Ω) (s t : Set Ω)
    (h : μ.toOuterMeasure s + μ.toOuterMeasure t < 1) :
    ∃ x, x ∉ s ∧ x ∉ t := by
  classical
  by_contra! hbad
  have huniv : s ∪ t = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact em (x ∈ s) |>.elim Or.inl (fun hs => Or.inr (hbad x hs))
  have hmass : μ.toOuterMeasure Set.univ = 1 :=
    (μ.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)
  have hle := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) s t
  rw [huniv, hmass] at hle
  exact (not_lt_of_ge hle) h

open scoped Classical in
/-- Combine a nonzero certificate with any independently estimated bad event.
The two events themselves need not be independent. -/
theorem exists_certificate_nonzero_not_bad {σ K : Type*}
    [Fintype σ] [Field K] [Fintype K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (bad : Set (σ → K)) (ε : ENNReal)
    (hbad : (PMF.uniformOfFintype (σ → K)).toOuterMeasure bad ≤ ε)
    (hsmall : (p.totalDegree : ENNReal) / Fintype.card K + ε < 1) :
    ∃ x : σ → K, eval x p ≠ 0 ∧ x ∉ bad := by
  have hprob := uniform_zero_probability_le p hp
  simpa only [Set.mem_ofPred_eq] using
    exists_avoiding_two_events (PMF.uniformOfFintype (σ → K))
      {x | eval x p = 0} bad ((add_le_add hprob hbad).trans_lt hsmall)

open scoped Classical in
/-- Ground-field certificate avoidance combined with an arbitrary finite-extension bad event. -/
theorem exists_mapped_certificate_nonzero_not_bad {σ k K : Type*}
    [Fintype σ] [Field k] [Field K] [Fintype K] [Algebra k K]
    (p : MvPolynomial σ k) (hp : p ≠ 0) (bad : Set (σ → K)) (ε : ENNReal)
    (hbad : (PMF.uniformOfFintype (σ → K)).toOuterMeasure bad ≤ ε)
    (hsmall : (p.totalDegree : ENNReal) / Fintype.card K + ε < 1) :
    ∃ x : σ → K, eval₂ (algebraMap k K) x p ≠ 0 ∧ x ∉ bad := by
  have hprob := uniform_mapped_zero_probability_le (K := K) p hp
  simpa only [Set.mem_ofPred_eq] using
    exists_avoiding_two_events (PMF.uniformOfFintype (σ → K))
      {x | eval₂ (algebraMap k K) x p = 0} bad ((add_le_add hprob hbad).trans_lt hsmall)

/-- A bijective change of coordinates preserves the uniform distribution. -/
theorem map_uniform_equiv {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] (e : A ≃ B) :
    PMF.map e (PMF.uniformOfFintype A) = PMF.uniformOfFintype B := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro a ha
    have hne : b ≠ e a := by
      intro h
      exact ha (by simpa using (congrArg e.symm h).symm)
    simp [hne]

open scoped Classical in
/-- The certificate/variance bridge is invariant under any finite coordinate
parametrization, for example the monomial coefficients of a tuple of polynomials. -/
theorem exists_coordinatized_certificate_nonzero_not_bad {Ω σ k K : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype σ] [Field k] [Field K] [Fintype K] [Algebra k K]
    (e : Ω ≃ (σ → K)) (p : MvPolynomial σ k) (hp : p ≠ 0)
    (bad : Set Ω) (ε : ENNReal)
    (hbad : (PMF.uniformOfFintype Ω).toOuterMeasure bad ≤ ε)
    (hsmall : (p.totalDegree : ENNReal) / Fintype.card K + ε < 1) :
    ∃ ω : Ω, eval₂ (algebraMap k K) (e ω) p ≠ 0 ∧ ω ∉ bad := by
  let zeros : Set (σ → K) := {x | eval₂ (algebraMap k K) x p = 0}
  have hprob : (PMF.uniformOfFintype Ω).toOuterMeasure (e ⁻¹' zeros) ≤
      (p.totalDegree : ENNReal) / Fintype.card K := by
    rw [← PMF.toOuterMeasure_map_apply, map_uniform_equiv]
    exact uniform_mapped_zero_probability_le p hp
  have h := exists_avoiding_two_events (PMF.uniformOfFintype Ω) (e ⁻¹' zeros) bad
    ((add_le_add hprob hbad).trans_lt hsmall)
  simpa [zeros] using h

end Erdos571.Certificate
