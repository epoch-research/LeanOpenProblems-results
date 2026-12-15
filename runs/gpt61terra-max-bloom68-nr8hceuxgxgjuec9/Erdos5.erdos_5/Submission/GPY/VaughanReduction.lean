import Submission.GPY.BVViaPrimitive
import Submission.GPY.PrefixHarmonic

/-!
# Primitive Vaughan means and conductor-weighted tails

This file formalizes the finite deduction from a relaxed form of Vaughan's
maximal primitive-character mean-value theorem to a weighted large-conductor
estimate.  The input uses slightly relaxed exponents compared with
Akbary–Hambrook, `/corpus/src/1309.2730/1309.2730.tex`, Theorem 1.  It is
proved unconditionally later in `GPY.VaughanMean`, using the maximal large
sieve, Pólya–Vinogradov, and the Vaughan Type-I/II decomposition; it is not
assumed as an axiom.
-/

open Finset Filter Real
open scoped BigOperators Topology

set_option maxHeartbeats 1000000

namespace GPY.VaughanReduction

open GPY.ScaleBounds GPY.PrimitiveCharacter GPY.PrimePowersCharacters
open GPY.ConductorDecomposition GPY.PrefixHarmonic

/-- Maximal *uncentered* von Mangoldt sum, as in Vaughan's mean theorem. -/
noncomputable def psiUncenteredMax (T q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.Icc 0 T).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun y => ‖psiCharacterSum q y χ‖)

theorem psiUncenteredMax_nonneg (T q : ℕ) (χ : DirichletCharacter ℂ q) :
    0 ≤ psiUncenteredMax T q χ := by
  have h := Finset.le_sup' (fun y => ‖psiCharacterSum q y χ‖)
    (show 0 ∈ Finset.Icc 0 T by simp)
  exact (norm_nonneg _).trans h

/-- A primitive character of conductor greater than one is nonprincipal. -/
theorem primitive_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hq : 1 < q) : χ ≠ 1 := by
  intro hχ
  subst χ
  have hcond : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
  have heq : (1 : DirichletCharacter ℂ q).conductor = q := hprim
  omega

/-- For a nonprincipal character, centering does nothing. -/
theorem psiMax_eq_uncentered {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (T : ℕ) : psiCharacterMax T q χ = psiUncenteredMax T q χ := by
  classical
  simp only [psiCharacterMax, psiUncenteredMax, psiCharacterError, hχ, if_false, sub_zero]

/-- The summand in the primitive uncentered Vaughan mean. -/
noncomputable def vaughanTerm (T q : ℕ) : ℝ :=
  ((q : ℝ) / (q.totient : ℝ)) *
    ∑ χ ∈ primitiveSet q, psiUncenteredMax T q χ

theorem vaughanTerm_nonneg (T q : ℕ) : 0 ≤ vaughanTerm T q := by
  apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact Finset.sum_nonneg (fun χ hχ => psiUncenteredMax_nonneg _ _ _)

/-- On conductors above one, the `1/φ`-weighted centered primitive summand
is the Vaughan summand divided by the conductor. -/
theorem primitiveWeighted_eq_vaughanTerm_div (T q : ℕ) (hq : 1 < q) :
    primitiveWeighted T q = vaughanTerm T q / (q : ℝ) := by
  classical
  have hqpos : 0 < q := by omega
  letI : NeZero q := ⟨hqpos.ne'⟩
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have heq : (∑ χ ∈ primitiveSet q, psiCharacterMax T q χ) =
      ∑ χ ∈ primitiveSet q, psiUncenteredMax T q χ := by
    apply Finset.sum_congr rfl
    intro χ hχ
    exact psiMax_eq_uncentered χ (primitive_ne_one χ ((mem_primitiveSet χ).mp hχ) hq) T
  change (∑ χ ∈ primitiveSet q, psiCharacterMax T q χ) / (q.totient : ℝ) =
    (((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ ∈ primitiveSet q, psiUncenteredMax T q χ) / (q : ℝ)
  rw [heq]
  field_simp

/-- An elementary consequence of any uniform prefix-average bound for the
Vaughan terms: the large-conductor tail costs one extra logarithm. -/
theorem primitiveWeighted_tail_le_of_prefix (T J Q : ℕ) (hJ : 1 ≤ J)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ n ∈ Finset.Ioc J Q, prefixSum (vaughanTerm T) n / (n : ℝ) ≤ M) :
    (∑ q ∈ Finset.Ioc J Q, primitiveWeighted T q) ≤ M * (1 + logScale Q) := by
  have heq : (∑ q ∈ Finset.Ioc J Q, primitiveWeighted T q) =
      ∑ q ∈ Finset.Ioc J Q, vaughanTerm T q / (q : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := (Finset.mem_Ioc.mp hq).1
    exact primitiveWeighted_eq_vaughanTerm_div T q (by omega)
  rw [heq]
  exact reciprocal_tail_le_prefix (vaughanTerm T) (vaughanTerm_nonneg T) J Q hJ M hM0 hM

/-- A relaxed polynomial expression dominating the classical Vaughan mean.
The exponents `3/4` and `11/12` are larger than the classical `2/3` and `5/6`,
leaving a power saving for every level strictly below one half. -/
noncomputable def vaughanShape (T Q : ℕ) : ℝ :=
  (T : ℝ) + Real.sqrt (T : ℝ) * (Q : ℝ) ^ 2 +
    (T : ℝ) ^ (3 / 4 : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) +
    (T : ℝ) ^ (11 / 12 : ℝ) * (Q : ℝ)

theorem vaughanShape_nonneg (T Q : ℕ) : 0 ≤ vaughanShape T Q := by
  unfold vaughanShape
  positivity

/-- A fixed-constant form of the Vaughan mean-value estimate. -/
def VaughanBound (C : ℝ) (K : ℕ) : Prop :=
  ∀ T Q : ℕ, 2 ≤ T → Q ≤ T →
    prefixSum (vaughanTerm T) Q ≤ C * logScale T ^ K * vaughanShape T Q

/-- The Vaughan primitive maximal mean-value proposition.  The constant and
logarithmic exponent are uniform in both `T` and `Q`.  It is proved later,
unconditionally, in `GPY.VaughanMean.vaughanPrimitiveMaximalMean`. -/
def VaughanPrimitiveMaximalMean : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ VaughanBound C K

/-- The uniform bound on a Vaughan prefix, divided by its endpoint. -/
theorem vaughan_prefix_ratio_le (C : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hbound : VaughanBound C K) (T J Q : ℕ) (hT : 2 ≤ T) (hJ : 1 ≤ J) (hQ : Q ≤ T) :
    ∀ n ∈ Finset.Ioc J Q,
      prefixSum (vaughanTerm T) n / (n : ℝ) ≤
        C * logScale T ^ K *
          ((T : ℝ) / (J : ℝ) + Real.sqrt (T : ℝ) * (Q : ℝ) +
            (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) +
            (T : ℝ) ^ (11 / 12 : ℝ)) := by
  intro n hn
  have hn' := Finset.mem_Ioc.mp hn
  have hnpos : 0 < n := by omega
  have hnQ : n ≤ Q := hn'.2
  have hnT : n ≤ T := hnQ.trans hQ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hJr : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJn : (J : ℝ) ≤ n := by exact_mod_cast (show J ≤ n by omega)
  have hnQr : (n : ℝ) ≤ Q := by exact_mod_cast hnQ
  have hL : 0 ≤ logScale T := by have := logScale_ge_one T; linarith
  let A : ℝ := C * logScale T ^ K
  have hA : 0 ≤ A := mul_nonneg hC (pow_nonneg hL _)
  have hdiv := div_le_div_of_nonneg_right (hbound T n hT hnT) hnr.le
  have hratio : vaughanShape T n / (n : ℝ) ≤
      (T : ℝ) / (J : ℝ) + Real.sqrt (T : ℝ) * (Q : ℝ) +
        (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) +
        (T : ℝ) ^ (11 / 12 : ℝ) := by
    have h1 : (T : ℝ) / (n : ℝ) ≤ (T : ℝ) / (J : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg T) hJr hJn
    have h2 : Real.sqrt (T : ℝ) * (n : ℝ) ≤ Real.sqrt (T : ℝ) * (Q : ℝ) :=
      mul_le_mul_of_nonneg_left hnQr (Real.sqrt_nonneg _)
    have h3 : (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤
        (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnQr) (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    have heq : vaughanShape T n / (n : ℝ) =
        (T : ℝ) / (n : ℝ) + Real.sqrt (T : ℝ) * (n : ℝ) +
          (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (n : ℝ) +
          (T : ℝ) ^ (11 / 12 : ℝ) := by
      unfold vaughanShape
      field_simp
      <;> ring
    rw [heq]
    linarith
  calc
    _ ≤ (A * vaughanShape T n) / (n : ℝ) := hdiv
    _ = A * (vaughanShape T n / (n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio hA

/-- The Vaughan mean implies the quantitative large-conductor tail estimate. -/
theorem primitiveWeighted_tail_le_of_vaughan (C : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hbound : VaughanBound C K) (T J Q : ℕ) (hT : 2 ≤ T) (hJ : 1 ≤ J) (hQ : Q ≤ T) :
    (∑ q ∈ Finset.Ioc J Q, primitiveWeighted T q) ≤
      (C * logScale T ^ K *
        ((T : ℝ) / (J : ℝ) + Real.sqrt (T : ℝ) * (Q : ℝ) +
          (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) +
          (T : ℝ) ^ (11 / 12 : ℝ))) * (1 + logScale Q) := by
  have hratio := vaughan_prefix_ratio_le C K hC hbound T J Q hT hJ hQ
  let M : ℝ := C * logScale T ^ K *
    ((T : ℝ) / (J : ℝ) + Real.sqrt (T : ℝ) * (Q : ℝ) +
      (T : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (Q : ℝ) +
      (T : ℝ) ^ (11 / 12 : ℝ))
  have hM0 : 0 ≤ M := by
    dsimp [M]
    have hL := logScale_ge_one T
    positivity
  exact primitiveWeighted_tail_le_of_prefix T J Q hJ M hM0 hratio

#print axioms primitive_ne_one
#print axioms psiMax_eq_uncentered
#print axioms primitiveWeighted_eq_vaughanTerm_div
#print axioms primitiveWeighted_tail_le_of_prefix
#print axioms vaughan_prefix_ratio_le
#print axioms primitiveWeighted_tail_le_of_vaughan

end GPY.VaughanReduction
