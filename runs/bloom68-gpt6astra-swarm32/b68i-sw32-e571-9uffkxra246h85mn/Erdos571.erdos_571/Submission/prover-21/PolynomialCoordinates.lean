import Submission.AlgebraicGraphMoments
import Submission.SchwartzZippelBridge

/-! Canonical bounded-monomial coefficient coordinates for random polynomial tuples. -/

namespace Erdos571

open MvPolynomial

/-- Multi-indices of bounded total degree, independently of any coefficient field. -/
abbrev BoundedMonomial (σ : Type*) (d : ℕ) :=
  {m : σ →₀ ℕ // m.sum (fun _ e => e) ≤ d}

instance boundedMonomialFinite (σ : Type*) [Finite σ] (d : ℕ) :
    Finite (BoundedMonomial σ d) := by
  classical
  let f : BoundedMonomial σ d → σ → Fin (d + 1) := fun m i =>
    ⟨m.val i, by
      have hle : m.val i ≤ m.val.sum (fun _ e => e) := by
        by_cases hi : m.val i = 0
        · simp [hi]
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hi)
      exact Nat.lt_succ_of_le (hle.trans m.property)⟩
  apply Finite.of_injective f
  intro m n h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

noncomputable instance boundedMonomialFintype (σ : Type*) [Finite σ] (d : ℕ) :
    Fintype (BoundedMonomial σ d) := Fintype.ofFinite _

section Coordinates

variable {σ K κ : Type*} [CommSemiring K] [Finite σ]

/-- The coefficients in the bounded-monomial basis. -/
noncomputable def boundedCoefficientEquiv (d : ℕ) :
    restrictTotalDegree σ K d ≃ₗ[K] (BoundedMonomial σ d → K) := by
  let b : Module.Basis (BoundedMonomial σ d) K (restrictTotalDegree σ K d) :=
    basisRestrictSupport K {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}
  exact b.equivFun

@[simp]
theorem boundedCoefficientEquiv_apply (d : ℕ) (p : restrictTotalDegree σ K d)
    (m : BoundedMonomial σ d) :
    boundedCoefficientEquiv d p m = coeff m.val (p : MvPolynomial σ K) := rfl

/-- Currying as a linear equivalence, with an ordinary product index. -/
def uncurryLinearEquiv (A B : Type*) : (A → B → K) ≃ₗ[K] (A × B → K) where
  toFun f ab := f ab.1 ab.2
  invFun f a b := f (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coefficient tuples for several bounded-degree polynomials. -/
noncomputable def boundedMultiCoefficientEquiv (κ : Type*) (d : ℕ) :
    (κ → restrictTotalDegree σ K d) ≃ₗ[K] ((κ × BoundedMonomial σ d) → K) :=
  (LinearEquiv.piCongrRight fun _ : κ => boundedCoefficientEquiv d).trans
    (uncurryLinearEquiv κ (BoundedMonomial σ d))

@[simp]
theorem boundedMultiCoefficientEquiv_apply (κ : Type*) (d : ℕ)
    (p : κ → restrictTotalDegree σ K d) (k : κ) (m : BoundedMonomial σ d) :
    boundedMultiCoefficientEquiv κ d p (k, m) = coeff m.val (p k : MvPolynomial σ K) := rfl

/-- Recover a degree-bounded polynomial from its coefficient coordinates. -/
theorem boundedPolynomial_eq_sum (d : ℕ) (p : restrictTotalDegree σ K d) :
    (p : MvPolynomial σ K) =
      ∑ m : BoundedMonomial σ d, monomial m.val (boundedCoefficientEquiv d p m) := by
  classical
  let b : Module.Basis (BoundedMonomial σ d) K (restrictTotalDegree σ K d) :=
    basisRestrictSupport K {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}
  have hb (m : BoundedMonomial σ d) : (b m : MvPolynomial σ K) = monomial m.val 1 := by
    change (((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K)
      {m : σ →₀ ℕ | m.sum (fun _ e => e) ≤ d}).symm (Finsupp.single m (1 : K))) :
      MvPolynomial σ K) = _
    simp [AddMonoidAlgebra.supportedEquivFinsupp]
    rfl

  have h := congrArg (fun p : restrictTotalDegree σ K d => (p : MvPolynomial σ K))
    (b.sum_equivFun p)
  have hcoeff : b.equivFun = boundedCoefficientEquiv (σ := σ) (K := K) d := by rfl
  simpa only [Submodule.coe_sum, Submodule.coe_smul, hb, hcoeff, smul_monomial,
    smul_eq_mul, mul_one] using h.symm

/-- Evaluation expressed as a finite linear combination of coefficient coordinates. -/
theorem boundedPolynomial_eval_eq_sum (d : ℕ) (p : restrictTotalDegree σ K d) (x : σ → K) :
    eval x p = ∑ m : BoundedMonomial σ d,
      boundedCoefficientEquiv d p m * m.val.prod (fun i e => x i ^ e) := by
  rw [boundedPolynomial_eq_sum d p, map_sum]
  simp only [eval_monomial]

end Coordinates

section CertificateBridge
set_option maxHeartbeats 1600000

open scoped ENNReal

variable {σ τ K k κ : Type*} [Field k] [Field K] [Algebra k K] [Fintype K]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ]

open scoped Classical in
/-- A nonzero polynomial certificate on coefficient coordinates leaves an
algebraic graph with at least half of its expected edges, when its zero probability
plus the elementary concentration error is less than one. -/
theorem exists_certificate_algebraicGraph (d : ℕ) (hd : 1 ≤ d)
    (Q : MvPolynomial (κ × BoundedMonomial (σ ⊕ τ) d) k) (hQ : Q ≠ 0)
    (hsmall : (Q.totalDegree : ℝ) / Fintype.card K +
      4 / algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) < 1) :
    ∃ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      eval₂ (algebraMap k K) (boundedMultiCoefficientEquiv κ d p) Q ≠ 0 ∧
      algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) / 2 ≤
        ((algebraicGraph d p).edgeFinset.card : ℝ) := by
  classical
  let e : (κ → restrictTotalDegree (σ ⊕ τ) K d) ≃
      ((κ × BoundedMonomial (σ ⊕ τ) d) → K) := (boundedMultiCoefficientEquiv κ d).toEquiv
  let zeros : Set ((κ × BoundedMonomial (σ ⊕ τ) d) → K) :=
    {c | eval₂ (algebraMap k K) c Q = 0}
  have hprob : (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d)).toOuterMeasure
      (e ⁻¹' zeros) ≤ (Q.totalDegree : ℝ≥0∞) / Fintype.card K := by
    rw [← PMF.toOuterMeasure_map_apply, Certificate.map_uniform_equiv]
    convert! Certificate.uniform_mapped_zero_probability_le (K := K) Q hQ using 1
    congr!
  have hq : (Fintype.card K : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := K))
  have hprobR := ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) hq) hprob
  change ((PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d)).toOuterMeasure
    {p | eval₂ (algebraMap k K) (e p) Q = 0}).toReal ≤ _ at hprobR
  rw [finite_pmf_event_toReal] at hprobR
  have hprobR' : (∑ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      if eval₂ (algebraMap k K) (boundedMultiCoefficientEquiv κ d p) Q = 0 then
        (PMF.uniformOfFintype (κ → restrictTotalDegree (σ ⊕ τ) K d) p).toReal else 0) ≤
        (Q.totalDegree : ℝ) / Fintype.card K := by
    simpa [e, zeros] using hprobR
  apply exists_good_algebraicGraph d hd
    (fun p => eval₂ (algebraMap k K) (boundedMultiCoefficientEquiv κ d p) Q ≠ 0)
  simp only [not_not]
  linarith [hprobR']

open scoped Classical in
/-- Convenient quantitative certificate/edge-count criterion. -/
theorem exists_certificate_algebraicGraph_of_large (d : ℕ) (hd : 1 ≤ d)
    (Q : MvPolynomial (κ × BoundedMonomial (σ ⊕ τ) d) k) (hQ : Q ≠ 0)
    (hdegree : 2 * Q.totalDegree ≤ Fintype.card K)
    (hmean : 8 < algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ)) :
    ∃ p : κ → restrictTotalDegree (σ ⊕ τ) K d,
      eval₂ (algebraMap k K) (boundedMultiCoefficientEquiv κ d p) Q ≠ 0 ∧
      algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) / 2 ≤
        ((algebraicGraph d p).edgeFinset.card : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hdeg : (Q.totalDegree : ℝ) / Fintype.card K ≤ 1 / 2 := by
    apply (div_le_iff₀ hq).mpr
    have h := hdegree
    have h' : 2 * (Q.totalDegree : ℝ) ≤ Fintype.card K := by exact_mod_cast h
    linarith
  have htail : 4 / algebraicMean (σ := σ) (τ := τ) (K := K) (κ := κ) < 1 / 2 := by
    apply (div_lt_iff₀ algebraicMean_pos).mpr
    linarith
  apply exists_certificate_algebraicGraph d hd Q hQ
  linarith

end CertificateBridge

end Erdos571
