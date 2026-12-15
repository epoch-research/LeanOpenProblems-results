import Submission.Basic

/-!
# From a polynomial clique bound to Erdős 126

This file proves the final asymptotic transfer conditional on an explicit
uniform bound for the prime support of every finite set of natural numbers.
The local specification below is written exactly as in `Submission.Spec`,
without importing that file or either of its conjectural declarations.
-/

namespace Erdos126Support.Asymptotic

open Filter Finset
open scoped Topology

/-- Product of the sums over ordered pairs of distinct elements. -/
def pairProduct (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

/-- Number of distinct prime factors of the off-diagonal product. -/
def score (A : Finset ℕ) : ℕ := (pairProduct A).primeFactors.card

/-- The greatest lower-bound predicate from the Erdős 126 specification. -/
def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

/-- The possible scores of sets of a given cardinality. -/
def possibleScores (n : ℕ) : Set ℕ :=
  { k | ∃ A : Finset ℕ, A.card = n ∧ score A = k }

/-- The minimum of the possible scores of sets of cardinality `n`. -/
noncomputable def minimumScore (n : ℕ) : ℕ := sInf (possibleScores n)

theorem possibleScores_nonempty (n : ℕ) : (possibleScores n).Nonempty :=
  ⟨score (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

/-- The infimum is an actual score: there is a set attaining it. -/
theorem minimumScore_attained (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ score A = minimumScore n :=
  Nat.sInf_mem (possibleScores_nonempty n)

/-- The attained minimum satisfies the exact greatest-lower-bound predicate. -/
theorem minimumScore_spec : IsMaximalAddFactorsCard minimumScore := by
  intro n
  constructor
  · intro A hA
    change minimumScore n ≤ score A
    exact Nat.sInf_le ⟨A, hA, rfl⟩
  · intro k hk
    obtain ⟨A, hA, hscore⟩ := minimumScore_attained n
    rw [← hscore]
    exact hk A hA

/-- Every function satisfying the specification takes the attained minimum. -/
theorem score_attained {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ score A = f n := by
  obtain ⟨A, hA, hscore⟩ := minimumScore_attained n
  have heq : f n = minimumScore n := (hf n).unique (minimumScore_spec n)
  exact ⟨A, hA, hscore.trans heq.symm⟩

/-- Transfer the uniform all-set bound to a specified function, for `n > 3`. -/
theorem polynomial_bound_for_spec_function
    (hbound : ∀ A : Finset ℕ, A.card ≤ 34 * (score A) ^ 6 + 1 ∨ A.card ≤ 3)
    {f : ℕ → ℕ} (hf : IsMaximalAddFactorsCard f) {n : ℕ} (hn : 3 < n) :
    n ≤ 34 * (f n) ^ 6 + 1 := by
  obtain ⟨A, hA, hscore⟩ := score_attained hf n
  rcases hbound A with h | h
  · simpa only [hA, hscore] using h
  · omega

/-- A sixth-degree upper bound on `n` in terms of `f n` forces `f n / log n`
to tend to infinity. -/
theorem tendsto_div_log_of_polynomial_bound (f : ℕ → ℕ)
    (hbound : ∀ n : ℕ, 3 < n → n ≤ 34 * (f n) ^ 6 + 1) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  have hlog6 : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 6 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, one_mul, add_zero] using h
  apply tendsto_atTop.mpr
  intro K
  let L : ℝ := max K 1
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right K 1)
  have hcpos : 0 < 68 * L ^ 6 := by positivity
  have hε : 0 < (1 : ℝ) / (68 * L ^ 6) := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ 6 / (n : ℝ) < 1 / (68 * L ^ 6) :=
    hlog6.eventually (eventually_lt_nhds hε)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hsmall] with n hn hsmalln
  have hnreal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpoly : (n : ℝ) ≤ 34 * (f n : ℝ) ^ 6 + 1 := by
    exact_mod_cast hbound n (by omega)
  have hdiv : ((Real.log (n : ℝ)) ^ 6 / (n : ℝ)) * (68 * L ^ 6) < 1 :=
    (lt_div_iff₀ hcpos).mp hsmalln
  have hdiv' : (68 * L ^ 6 * (Real.log (n : ℝ)) ^ 6) / (n : ℝ) < 1 := by
    convert hdiv using 1; ring
  have hprod : 68 * L ^ 6 * (Real.log (n : ℝ)) ^ 6 < (n : ℝ) := by
    simpa only [one_mul] using (div_lt_iff₀ hnpos).mp hdiv'
  have hhalf : 34 * (L * Real.log (n : ℝ)) ^ 6 < (n : ℝ) / 2 := by
    rw [mul_pow]
    nlinarith only [hprod]
  have hscore : L * Real.log (n : ℝ) ≤ (f n : ℝ) := by
    by_contra h
    have hlt : (f n : ℝ) < L * Real.log (n : ℝ) := lt_of_not_ge h
    have hpow : (f n : ℝ) ^ 6 ≤ (L * Real.log (n : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 6
    linarith
  have hratio : L ≤ (f n : ℝ) / Real.log (n : ℝ) :=
    (le_div_iff₀ hlogpos).mpr hscore
  exact (le_max_left K 1).trans hratio

/-- A uniform polynomial clique bound implies the exact Erdős 126 conclusion.
The only substantive hypothesis is the displayed bound on *all* finite sets;
it is not postulated as an axiom in this file. -/
theorem erdos_126_of_polynomial_clique_bound
    (hbound : ∀ A : Finset ℕ, A.card ≤ 34 * (score A) ^ 6 + 1 ∨ A.card ≤ 3) :
    ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
      Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  apply tendsto_div_log_of_polynomial_bound f
  intro n hn
  exact polynomial_bound_for_spec_function hbound hf hn

end Erdos126Support.Asymptotic
