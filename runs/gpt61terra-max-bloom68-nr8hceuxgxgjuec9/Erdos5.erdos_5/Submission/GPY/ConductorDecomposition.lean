import Submission.GPY.InducedCharacters
import Submission.GPY.TotientHarmonic

/-!
# Decomposing character means by their primitive conductors

The primitive inducer of a character is uniquely determined.  We inject the
characters modulo `q` into the dependent finite family of primitive characters
of all divisors of `q`.  This gives a nonnegative finite-sum upper bound
without assuming any analytic result about primes.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.ConductorDecomposition

open GPY.PrimitiveCharacter GPY.PrimePowersCharacters GPY.InducedCharacters
open GPY.TotientHarmonic GPY.ScaleBounds

/-- The conductor together with its canonically associated primitive character. -/
noncomputable def primitiveInducer {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

/-- Lift a character to `q` when its level divides `q`. -/
noncomputable def liftToLevel (q : ℕ) (x : Σ r : ℕ, DirichletCharacter ℂ r) :
    DirichletCharacter ℂ q := by
  classical
  exact if h : x.1 ∣ q then DirichletCharacter.changeLevel h x.2 else 1

theorem lift_primitiveInducer {q : ℕ} (χ : DirichletCharacter ℂ q) :
    liftToLevel q (primitiveInducer χ) = χ := by
  classical
  unfold liftToLevel primitiveInducer
  split_ifs with h
  · exact χ.changeLevel_primitiveCharacter
  · exact (h χ.conductor_dvd_level).elim

/-- Uniqueness of the primitive inducer, including its modulus. -/
theorem primitiveInducer_injective (q : ℕ) :
    Function.Injective (@primitiveInducer q) := by
  intro χ ψ h
  have hh := congrArg (liftToLevel q) h
  simpa only [lift_primitiveInducer] using hh

/-- Total maximal centered von Mangoldt error over primitive characters of a
fixed modulus. -/
noncomputable def primitivePsiMaxSum (T r : ℕ) : ℝ :=
  ∑ ψ ∈ primitiveSet r, psiCharacterMax T r ψ

theorem primitivePsiMaxSum_nonneg (T r : ℕ) : 0 ≤ primitivePsiMaxSum T r :=
  Finset.sum_nonneg (fun ψ hψ => psiCharacterMax_nonneg _ _ _)

/-- The sum over all induced characters is at most the sum over primitive
characters of conductors dividing `q`. -/
theorem sum_induced_le_sum_divisor_primitive (T q : ℕ) (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q,
      psiCharacterMax T χ.conductor χ.primitiveCharacter) ≤
      ∑ r ∈ q.divisors, primitivePsiMaxSum T r := by
  classical
  let U := (Finset.univ : Finset (DirichletCharacter ℂ q)).image primitiveInducer
  let V := q.divisors.sigma primitiveSet
  let f : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x =>
    psiCharacterMax T x.1 x.2
  have hsub : U ⊆ V := by
    intro x hx
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_sigma.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hq.ne'⟩,
      (mem_primitiveSet _).2 χ.primitiveCharacter_isPrimitive⟩
  have hleft : (∑ x ∈ U, f x) = ∑ χ : DirichletCharacter ℂ q,
      psiCharacterMax T χ.conductor χ.primitiveCharacter := by
    rw [Finset.sum_image (primitiveInducer_injective q).injOn]
    rfl
  have hright : (∑ x ∈ V, f x) = ∑ r ∈ q.divisors, primitivePsiMaxSum T r := by
    rw [Finset.sum_sigma]
    rfl
  rw [← hleft, ← hright]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro x hx hnot
  exact psiCharacterMax_nonneg _ _ _

/-- The weighted induced mean is controlled by the primitive divisor sum. -/
theorem inducedPrimitiveMean_le_divisors (T q : ℕ) (hq : 0 < q) :
    inducedPrimitiveMean T q ≤
      (∑ r ∈ q.divisors, primitivePsiMaxSum T r) / (q.totient : ℝ) := by
  unfold inducedPrimitiveMean
  exact div_le_div_of_nonneg_right (sum_induced_le_sum_divisor_primitive T q hq)
    (Nat.cast_nonneg _)


/-- Primitive discrepancies weighted by the reciprocal totient. -/
noncomputable def primitiveWeighted (T : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun r => primitivePsiMaxSum T r / (r.totient : ℝ), by simp⟩

/-- The reciprocal totient, extended by zero at zero. -/
noncomputable def invTotient : ArithmeticFunction ℝ :=
  ⟨fun r => 1 / (r.totient : ℝ), by simp⟩

theorem primitiveWeighted_nonneg (T r : ℕ) : 0 ≤ primitiveWeighted T r := by
  exact div_nonneg (primitivePsiMaxSum_nonneg _ _) (Nat.cast_nonneg _)

theorem invTotient_nonneg (r : ℕ) : 0 ≤ invTotient r := by
  change 0 ≤ 1 / (r.totient : ℝ)
  positivity

/-- Totient supermultiplicativity turns the conductor divisor sum into a
Dirichlet convolution. -/
theorem inducedPrimitiveMean_le_convolution (T q : ℕ) (hq : 0 < q) :
    inducedPrimitiveMean T q ≤ (primitiveWeighted T * invTotient) q := by
  have hdiv := inducedPrimitiveMean_le_divisors T q hq
  apply hdiv.trans
  rw [Finset.sum_div, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun r m => primitiveWeighted T r * invTotient m)]
  apply Finset.sum_le_sum
  intro r hr
  have hrdvd : r ∣ q := (Nat.mem_divisors.mp hr).1
  have hrpos : 0 < r := Nat.pos_of_mem_divisors hr
  have hmpos : 0 < q / r := Nat.div_pos (Nat.le_of_dvd hq hrdvd) hrpos
  have hmul : r * (q / r) = q := Nat.mul_div_cancel' hrdvd
  have hφprod : (0 : ℝ) < (r.totient : ℝ) * ((q / r).totient : ℝ) := by
    have hrφ : (0 : ℝ) < r.totient := by exact_mod_cast (Nat.totient_pos.mpr hrpos)
    have hmφ : (0 : ℝ) < (q / r).totient := by exact_mod_cast (Nat.totient_pos.mpr hmpos)
    positivity
  have hφle : (r.totient : ℝ) * ((q / r).totient : ℝ) ≤ (q.totient : ℝ) := by
    have h := Nat.totient_super_multiplicative r (q / r)
    rw [hmul] at h
    exact_mod_cast h
  change primitivePsiMaxSum T r / (q.totient : ℝ) ≤
    (primitivePsiMaxSum T r / (r.totient : ℝ)) * (1 / ((q / r).totient : ℝ))
  calc
    _ ≤ primitivePsiMaxSum T r / ((r.totient : ℝ) * ((q / r).totient : ℝ)) :=
      div_le_div_of_nonneg_left (primitivePsiMaxSum_nonneg T r) hφprod hφle
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring

/-- Summing reciprocal totients costs at most three elementary logarithms. -/
theorem sum_invTotient_le_log_cube (Q : ℕ) :
    (∑ m ∈ Finset.Icc 1 Q, invTotient m) ≤ logScale Q ^ 3 := by
  have hL : 0 ≤ logScale Q := by have := logScale_ge_one Q; linarith
  have hpoint (m : ℕ) (hm : m ∈ Finset.Icc 1 Q) :
      invTotient m ≤ logScale Q ^ 2 * (1 / (m : ℝ)) := by
    have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hmle : m ≤ Q := (Finset.mem_Icc.mp hm).2
    have hlog : Real.log (m : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (by exact_mod_cast hmpos) (by exact_mod_cast hmle)
    have hmL : 0 ≤ 1 + Real.log (m : ℝ) := by
      have := Real.log_natCast_nonneg m
      linarith
    have hsq : (1 + Real.log (m : ℝ)) ^ 2 ≤ logScale Q ^ 2 := by
      apply pow_le_pow_left₀ hmL
      dsimp [logScale]
      linarith
    have hratio := (totient_ratio_le_log_sq m hmpos).trans hsq
    have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
    have hφreal : (m.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hmpos).ne'
    change 1 / (m.totient : ℝ) ≤ logScale Q ^ 2 * (1 / (m : ℝ))
    calc
      _ = ((m : ℝ) / (m.totient : ℝ)) * (1 / (m : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
  have hharm : (∑ m ∈ Finset.Icc 1 Q, (1 / (m : ℝ))) = (harmonic Q : ℝ) := by
    simp [harmonic_eq_sum_Icc, one_div]
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 Q, logScale Q ^ 2 * (1 / (m : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = logScale Q ^ 2 * (harmonic Q : ℝ) := by rw [← Finset.mul_sum, hharm]
    _ ≤ logScale Q ^ 2 * logScale Q := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact harmonic_le_one_add_log Q
    _ = _ := by ring

/-- After summing over all moduli, the inducing-character bookkeeping costs
only the reciprocal-totient sum, hence three logarithms. -/
theorem inducedPrimitiveMean_sum_le_weighted (T Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, inducedPrimitiveMean T q) ≤
      logScale Q ^ 3 * (∑ r ∈ Finset.Icc 1 Q, primitiveWeighted T r) := by
  classical
  let A := Finset.Ioc 0 Q
  have hA : A = Finset.Icc 1 Q := by
    ext n
    simp only [A, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hpoint : (∑ q ∈ Finset.Icc 1 Q, inducedPrimitiveMean T q) ≤
      ∑ q ∈ A, (primitiveWeighted T * invTotient) q := by
    rw [hA]
    exact Finset.sum_le_sum (fun q hq => inducedPrimitiveMean_le_convolution T q
      (Finset.mem_Icc.mp hq).1)
  have hbox : (∑ q ∈ A, (primitiveWeighted T * invTotient) q) ≤
      (∑ r ∈ A, primitiveWeighted T r) * (∑ m ∈ A, invTotient m) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    have hnonneg (x : ℕ × ℕ) : 0 ≤ primitiveWeighted T x.1 * invTotient x.2 :=
      mul_nonneg (primitiveWeighted_nonneg _ _) (invTotient_nonneg _)
    calc
      _ ≤ ∑ x ∈ A.product A, primitiveWeighted T x.1 * invTotient x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hnot
        exact hnonneg x
      _ = _ := by
        rw [Finset.product_eq_sprod, Finset.sum_product, ← Finset.sum_mul_sum]
  have hweighted : 0 ≤ ∑ r ∈ A, primitiveWeighted T r :=
    Finset.sum_nonneg (fun r hr => primitiveWeighted_nonneg _ _)
  have hinv : (∑ m ∈ A, invTotient m) ≤ logScale Q ^ 3 := by
    rw [hA]
    exact sum_invTotient_le_log_cube Q
  calc
    _ ≤ (∑ r ∈ A, primitiveWeighted T r) * (∑ m ∈ A, invTotient m) := hpoint.trans hbox
    _ ≤ (∑ r ∈ A, primitiveWeighted T r) * logScale Q ^ 3 :=
      mul_le_mul_of_nonneg_left hinv hweighted
    _ = _ := by rw [hA, mul_comm]


/-- Full finite character-mean reduction to primitive conductors, with an
explicit lifting error.  No distribution estimate is used. -/
theorem psiCharacterMean_sum_le_primitive (T Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      (∑ χ : DirichletCharacter ℂ q, psiCharacterMax T q χ) / (q.totient : ℝ)) ≤
      logScale Q ^ 3 * (∑ r ∈ Finset.Icc 1 Q, primitiveWeighted T r) +
        (Q : ℝ) * ((Nat.log 2 T : ℝ) * Real.log Q) := by
  exact (psiCharacterMean_sum_le_induced_add_log T Q).trans
    (add_le_add_left (inducedPrimitiveMean_sum_le_weighted T Q) _)

#print axioms psiCharacterMean_sum_le_primitive
#print axioms inducedPrimitiveMean_le_convolution
#print axioms sum_invTotient_le_log_cube
#print axioms inducedPrimitiveMean_sum_le_weighted

#print axioms lift_primitiveInducer
#print axioms primitiveInducer_injective
#print axioms sum_induced_le_sum_divisor_primitive
#print axioms inducedPrimitiveMean_le_divisors

end GPY.ConductorDecomposition
