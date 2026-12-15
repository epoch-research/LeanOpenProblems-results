import Submission.Maynard.NonSquarefreeTail
import Submission.Maynard.PrimeBWeights

/-!
# Uniform squarefree reciprocal-totient harmonic sum

When the wheel contains all primes through `D`, the squarefree
wheel-coprime sum of `1/φ(n)` is close to the ordinary coprime harmonic sum.
The `1/φ(n)-1/n` correction is a large-divisor convolution tail, while the
nonsquarefree contribution is controlled by a large-prime-square union bound.
Together with the uniform residue estimate, this gives an explicit elementary
`(φ(W)/W) log N` asymptotic with a growing wheel.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.SquarefreeHarmonic

open Maynard.CollisionBudget Maynard.TotientWeights Maynard.PrimeBWeights
open Maynard.CoprimeHarmonic Maynard.NonSquarefreeTail
open GPY.DivisorSquareTail GPY.ScaleBounds

/-- Reciprocal weight on integers coprime to the wheel. -/
noncomputable def coprimeReciprocal (W n : ℕ) : ℝ :=
  if Nat.Coprime W n then 1 / (n : ℝ) else 0

theorem coprimeReciprocal_nonneg (W n : ℕ) : 0 ≤ coprimeReciprocal W n := by
  unfold coprimeReciprocal
  split_ifs <;> positivity

/-- Large wheel-coprime part of the squarefree `1/(nφ(n))` auxiliary
arithmetic function. -/
noncomputable def auxTailAF (W D : ℕ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if D < n ∧ Nat.Coprime W n then squarefreeAux n else 0, by simp⟩

theorem auxTailAF_nonneg (W D n : ℕ) : 0 ≤ auxTailAF W D n := by
  change 0 ≤ if D < n ∧ Nat.Coprime W n then squarefreeAux n else 0
  split_ifs <;> simp [squarefreeAux_nonneg]

theorem auxTailAF_apply (W D n : ℕ) :
    auxTailAF W D n = if D < n ∧ Nat.Coprime W n then squarefreeAux n else 0 := rfl

/-- For a squarefree wheel-coprime integer, every nonunit divisor is beyond
the wheel cutoff, so the totient correction is exactly the large auxiliary
convolution tail. -/
theorem invPhi_eq_reciprocal_add_auxTail {W D n : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) (hn : 0 < n)
    (hsq : Squarefree n) (hc : Nat.Coprime W n) :
    1 / (n.totient : ℝ) = 1 / (n : ℝ) + (auxTailAF W D * reciprocalAF) n := by
  classical
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have hrest (d : ℕ) (hd : d ∈ n.divisors.erase 1) :
      auxTailAF W D d = squarefreeAux d := by
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have hddvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd hn
    have hdW := Nat.Coprime.of_dvd_right hddvd hc
    have hlarge := cutoff_lt_of_coprime_nonunit hW hdpos hd1 hdW
    rw [auxTailAF_apply, if_pos ⟨hlarge, hdW⟩]
  have htail : (auxTailAF W D * reciprocalAF) n =
      ∑ d ∈ n.divisors.erase 1, squarefreeAux d * reciprocalAF (n / d) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => auxTailAF W D d * reciprocalAF m)]
    rw [← Finset.sum_erase_add n.divisors
      (fun d => auxTailAF W D d * reciprocalAF (n / d)) h1]
    have hz : auxTailAF W D 1 = 0 := by
      rw [auxTailAF_apply, if_neg]
      · intro h
        omega
    rw [hz, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hrest d hd]
  have hfull : (squarefreeAux * reciprocalAF) n =
      1 / (n : ℝ) +
        ∑ d ∈ n.divisors.erase 1, squarefreeAux d * reciprocalAF (n / d) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => squarefreeAux d * reciprocalAF m)]
    rw [← Finset.add_sum_erase n.divisors
      (fun d => squarefreeAux d * reciprocalAF (n / d)) h1]
    simp [squarefreeAux, reciprocalAF]
  rw [← squarefreeAux_mul_reciprocal hn hsq, hfull, htail]

/-- Pointwise upper comparison with the ordinary coprime reciprocal and
the nonnegative auxiliary convolution tail. -/
theorem harmonicWeight_le_coprime_add_auxTail {W D n : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) :
    harmonicWeight W n ≤ coprimeReciprocal W n + (auxTailAF W D * reciprocalAF) n := by
  classical
  have hconv0 : 0 ≤ (auxTailAF W D * reciprocalAF) n := by
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg (fun a ha => mul_nonneg (auxTailAF_nonneg _ _ _) (reciprocalAF_nonneg _))
  by_cases hsq : Squarefree n
  · by_cases hc : Nat.Coprime W n
    · have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
      change (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) ≤
        (if Nat.Coprime W n then 1 / (n : ℝ) else 0) + _
      rw [if_pos ⟨hsq, hc⟩, if_pos hc]
      exact (invPhi_eq_reciprocal_add_auxTail hD hW hn hsq hc).le
    · have hh : harmonicWeight W n = 0 := by
        unfold harmonicWeight
        rw [if_neg (fun h => hc h.2)]
      rw [hh]
      exact add_nonneg (coprimeReciprocal_nonneg W n) hconv0
  · have hh : harmonicWeight W n = 0 := by
      unfold harmonicWeight
      rw [if_neg (fun h => hsq h.1)]
    rw [hh]
    exact add_nonneg (coprimeReciprocal_nonneg W n) hconv0

/-- Pointwise lower comparison, with the nonsquarefree part explicitly
retained as a separate nonnegative error. -/
theorem coprimeReciprocal_le_harmonic_add_bad (W n : ℕ) :
    coprimeReciprocal W n ≤ harmonicWeight W n + badSquarefreeWeight W n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [coprimeReciprocal, harmonicWeight, badSquarefreeWeight]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hc : Nat.Coprime W n
    · by_cases hsq : Squarefree n
      · have hφ : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hnpos
        have hφle : (n.totient : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.totient_le n
        change (if Nat.Coprime W n then 1 / (n : ℝ) else 0) ≤
          (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) +
            (if Nat.Coprime W n ∧ ¬ Squarefree n then 1 / (n : ℝ) else 0)
        rw [if_pos hc, if_pos ⟨hsq, hc⟩, if_neg (fun h => h.2 hsq), add_zero]
        exact one_div_le_one_div_of_le hφ hφle
      · change (if Nat.Coprime W n then 1 / (n : ℝ) else 0) ≤
          (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) +
            (if Nat.Coprime W n ∧ ¬ Squarefree n then 1 / (n : ℝ) else 0)
        rw [if_pos hc, if_neg (fun h => hsq h.1), if_pos ⟨hc, hsq⟩, zero_add]
    · have hb : badSquarefreeWeight W n = 0 := by
        unfold badSquarefreeWeight
        rw [if_neg (fun h => hc h.1)]
      have hh : harmonicWeight W n = 0 := by
        unfold harmonicWeight
        rw [if_neg (fun h => hc h.2)]
      have hr : coprimeReciprocal W n = 0 := by simp [coprimeReciprocal, hc]
      rw [hb, hh, hr]
      norm_num

/-- The finite large auxiliary tail has a uniform square-root bound. -/
theorem sum_auxTailAF_le {W D N : ℕ} (hD : 0 < D) :
    (∑ n ∈ Finset.Icc 1 N, auxTailAF W D n) ≤
      Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ)) := by
  classical
  let T := (Finset.Ioc D N).filter Squarefree
  have hset : (Finset.Icc 1 N).filter (fun n => D < n ∧ Squarefree n) = T := by
    ext n
    simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hsq : Squarefree n <;> simp [hsq] <;> omega
  have hpoint : (∑ n ∈ Finset.Icc 1 N, auxTailAF W D n) ≤
      ∑ n ∈ Finset.Icc 1 N, if D < n ∧ Squarefree n then squareWeight 2 n else 0 := by
    apply Finset.sum_le_sum
    intro n hn
    by_cases hdn : D < n <;> by_cases hsq : Squarefree n <;> by_cases hc : Nat.Coprime W n
    · rw [auxTailAF_apply, if_pos ⟨hdn, hc⟩, if_pos ⟨hdn, hsq⟩]
      exact squarefreeAux_le_squareWeight n
    · rw [auxTailAF_apply, if_neg (fun h => hc h.2), if_pos ⟨hdn, hsq⟩]
      exact squareWeight_nonneg 2 n
    · have hz : squarefreeAux n = 0 := by simp [squarefreeAux, hsq]
      rw [auxTailAF_apply, if_pos ⟨hdn, hc⟩, if_neg (fun h => hsq h.2), hz]
    · rw [auxTailAF_apply, if_neg (fun h => hc h.2), if_neg (fun h => hsq h.2)]
    · rw [auxTailAF_apply, if_neg (fun h => hdn h.1), if_neg (fun h => hdn h.1)]
    · rw [auxTailAF_apply, if_neg (fun h => hdn h.1), if_neg (fun h => hdn h.1)]
    · rw [auxTailAF_apply, if_neg (fun h => hdn h.1), if_neg (fun h => hdn h.1)]
    · rw [auxTailAF_apply, if_neg (fun h => hdn h.1), if_neg (fun h => hdn h.1)]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, if D < n ∧ Squarefree n then squareWeight 2 n else 0 := hpoint
    _ = ∑ n ∈ T, squareWeight 2 n := by rw [← Finset.sum_filter, hset]
    _ ≤ _ := by simpa using squareWeight_tail_le_sqrt 2 (R := N) hD

/-- Summing the large auxiliary convolution costs at most one harmonic
factor. -/
theorem sum_auxTail_convolution_le {W D N : ℕ} (hD : 0 < D) :
    (∑ n ∈ Finset.Icc 1 N, (auxTailAF W D * reciprocalAF) n) ≤
      Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ)) *
        (harmonic N : ℝ) := by
  classical
  let A := Finset.Ioc 0 N
  have hA : A = Finset.Icc 1 N := by
    ext n
    simp only [A, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hbox : (∑ n ∈ A, (auxTailAF W D * reciprocalAF) n) ≤
      (∑ d ∈ A, auxTailAF W D d) * (∑ m ∈ A, reciprocalAF m) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ x ∈ A.product A, auxTailAF W D x.1 * reciprocalAF x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hnot
        exact mul_nonneg (auxTailAF_nonneg _ _ _) (reciprocalAF_nonneg _)
      _ = _ := by rw [Finset.product_eq_sprod, Finset.sum_product, ← Finset.sum_mul_sum]
  have haux : (∑ d ∈ A, auxTailAF W D d) ≤
      Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ)) := by
    rw [hA]
    exact sum_auxTailAF_le hD
  have hh : (∑ m ∈ A, reciprocalAF m) = (harmonic N : ℝ) := by
    rw [hA]
    simp [reciprocalAF, harmonic_eq_sum_Icc, one_div]
  have hh0 : 0 ≤ (harmonic N : ℝ) := by
    rw [← hh]
    exact Finset.sum_nonneg (fun m hm => reciprocalAF_nonneg m)
  calc
    _ = ∑ n ∈ A, (auxTailAF W D * reciprocalAF) n := by rw [hA]
    _ ≤ (∑ d ∈ A, auxTailAF W D d) * (∑ m ∈ A, reciprocalAF m) := hbox
    _ ≤ (Real.sqrt (∑' n : ℕ, squareWeight 4 n) * Real.sqrt (1 / (D : ℝ))) *
        (harmonic N : ℝ) := by rw [hh]; exact mul_le_mul_of_nonneg_right haux hh0

#print axioms invPhi_eq_reciprocal_add_auxTail
#print axioms harmonicWeight_le_coprime_add_auxTail
#print axioms coprimeReciprocal_le_harmonic_add_bad
#print axioms sum_auxTailAF_le
#print axioms sum_auxTail_convolution_le

end Maynard.SquarefreeHarmonic
