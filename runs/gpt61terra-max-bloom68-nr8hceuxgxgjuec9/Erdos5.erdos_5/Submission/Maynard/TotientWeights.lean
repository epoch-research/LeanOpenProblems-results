import Submission.Maynard.CollisionBudget
import Submission.GPY.TotientHarmonic
import Submission.GPY.DivisorSquareTail
import Submission.GPY.CollisionDivisors
import Submission.GPY.PrimeVariationSums

/-!
# Elementary one-dimensional totient weights for the collision budget

The local inequality `n/φ(n) ≤ 2^ω(n)` and the squarefree divisor identity
`n/φ(n)=∑_{d|n}1/φ(d)` yield a sharp-order `O(log R)` bound for the
squarefree reciprocal-totient sum, uniformly in the pre-sieve modulus.  A
Cauchy--Schwarz argument also supplies a power-saving tail for reciprocal
squares of totients.  All inputs here are elementary finite Euler products
and previously verified divisor-square summability.
-/

open Finset Filter
open scoped BigOperators ArithmeticFunction.omega Topology

namespace Maynard.TotientWeights

open Maynard.CollisionBudget Maynard.PrimeKernel GPY.TotientHarmonic
open GPY.DivisorSquareTail GPY.CollisionDivisors GPY.PrimeVariationSums GPY.ScaleBounds

/-- Each local totient-ratio factor is at most two. -/
theorem prime_ratio_factor_le_two {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hp2
  have hfac : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  rw [← one_div]
  apply (div_le_iff₀ hfac).2
  linarith

/-- The totient ratio is at most two for each distinct prime factor. -/
theorem totient_ratio_le_two_pow_omega {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (((2 ^ ω n : ℕ) : ℝ)) := by
  classical
  rw [totient_ratio_eq_product n hn]
  calc
    _ ≤ ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hp2
        exact inv_nonneg.mpr (by linarith)
      · intro p hp
        exact prime_ratio_factor_le_two (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by rw [Finset.prod_const, ← omega_eq_card_primeFactors]; norm_cast

/-- Real-valued reciprocal totient as an arithmetic function. -/
noncomputable def invPhiAF : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n.totient : ℝ), by simp⟩

theorem invPhiAF_apply (n : ℕ) : invPhiAF n = 1 / (n.totient : ℝ) := rfl

theorem invPhiAF_multiplicative : invPhiAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [invPhiAF]
  · intro m n hm hn hcop
    simp only [invPhiAF_apply, Nat.totient_mul hcop, Nat.cast_mul]
    ring

/-- Real-valued identity function, as a multiplicative arithmetic function. -/
noncomputable def idAF : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ), by simp⟩

theorem idAF_apply (n : ℕ) : idAF n = (n : ℝ) := rfl

theorem idAF_multiplicative : idAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [idAF]
  · intro m n hm hn hc
    simp [idAF]

/-- For squarefree `n`, the standard divisor sum equals the totient ratio. -/
theorem sum_invPhi_divisors {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, 1 / (d.totient : ℝ)) = (n : ℝ) / (n.totient : ℝ) := by
  change (∑ d ∈ n.divisors, invPhiAF d) = _
  rw [← invPhiAF_multiplicative.prodPrimeFactors_one_add_of_squarefree hn]
  calc
    _ = ∏ p ∈ n.primeFactors, idAF p / phiAF p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hφ : (p.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp'.pos).ne'
      have hφeq : (p.totient : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp', Nat.cast_sub hp'.one_le]
        norm_num
      simp only [invPhiAF_apply, idAF_apply, phiAF_apply]
      field_simp
      rw [hφeq]
      ring
    _ = idAF n / phiAF n := by
      rw [Finset.prod_div_distrib, idAF_multiplicative.prod_primeFactors hn,
        phiAF_multiplicative.prod_primeFactors hn]
    _ = _ := rfl

/-- Squarefree `1/(nφ(n))` as an arithmetic function. -/
noncomputable def squarefreeAux : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if Squarefree n then 1 / ((n : ℝ) * (n.totient : ℝ)) else 0, by simp⟩

theorem squarefreeAux_nonneg (n : ℕ) : 0 ≤ squarefreeAux n := by
  change 0 ≤ if Squarefree n then 1 / ((n : ℝ) * (n.totient : ℝ)) else 0
  split_ifs <;> positivity

/-- The reciprocal arithmetic function. -/
noncomputable def reciprocalAF : ArithmeticFunction ℝ :=
  ⟨fun n => 1 / (n : ℝ), by simp⟩

theorem reciprocalAF_nonneg (n : ℕ) : 0 ≤ reciprocalAF n := by
  change 0 ≤ 1 / (n : ℝ)
  positivity

/-- On a positive squarefree integer the convolution recovers the
reciprocal totient exactly. -/
theorem squarefreeAux_mul_reciprocal {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) :
    (squarefreeAux * reciprocalAF) n = 1 / (n.totient : ℝ) := by
  classical
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d m => squarefreeAux d * reciprocalAF m)]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  calc
    _ = ∑ d ∈ n.divisors, (1 / (d.totient : ℝ)) * (1 / (n : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hdsq := Squarefree.squarefree_of_dvd hdvd hsq
      have hdpos := Nat.pos_of_mem_divisors hd
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hq0 : ((n / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
      have hφd : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      simp only [squarefreeAux, hdsq, if_true, reciprocalAF, ArithmeticFunction.coe_mk]
      rw [← hmul]
      field_simp
    _ = (∑ d ∈ n.divisors, 1 / (d.totient : ℝ)) * (1 / (n : ℝ)) := by
      rw [Finset.sum_mul]
    _ = _ := by rw [sum_invPhi_divisors hsq]; field_simp

/-- The restricted reciprocal-totient weight is pointwise bounded by the
nonnegative convolution, including nonsquarefree inputs. -/
theorem harmonicWeight_le_convolution (W n : ℕ) :
    harmonicWeight W n ≤ (squarefreeAux * reciprocalAF) n := by
  classical
  by_cases hsq : Squarefree n
  · have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
    rw [squarefreeAux_mul_reciprocal hn hsq]
    change (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) ≤ _
    by_cases hc : Nat.Coprime W n
    · rw [if_pos ⟨hsq, hc⟩]
    · rw [if_neg (fun h => hc h.2)]
      positivity
  · have hnonneg : 0 ≤ (squarefreeAux * reciprocalAF) n := by
      rw [ArithmeticFunction.mul_apply]
      exact Finset.sum_nonneg (fun a ha => mul_nonneg (squarefreeAux_nonneg _) (reciprocalAF_nonneg _))
    simpa [harmonicWeight, hsq] using hnonneg

/-- The auxiliary weight is bounded by the summable squarefree
`2^ω(n)/n²` majorant. -/
theorem squarefreeAux_le_squareWeight (n : ℕ) :
    squarefreeAux n ≤ squareWeight 2 n := by
  classical
  by_cases hsq : Squarefree n
  · have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
    have hratio := totient_ratio_le_two_pow_omega hn
    have hsq0 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    change (if Squarefree n then 1 / ((n : ℝ) * (n.totient : ℝ)) else 0) ≤
      (if Squarefree n then (((2 ^ ω n : ℕ) : ℝ) / (n : ℝ) ^ 2) else 0)
    rw [if_pos hsq, if_pos hsq]
    calc
      _ = ((n : ℝ) / (n.totient : ℝ)) / (n : ℝ) ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hratio hsq0
  · simp [squarefreeAux, squareWeight, hsq]

/-- The squarefree auxiliary weight is summable, with a uniform finite-sum
bound given by the verified `2^ω/n²` majorant. -/
theorem squarefreeAux_sum_le (R : ℕ) :
    (∑ n ∈ Finset.Icc 1 R, squarefreeAux n) ≤ ∑' n : ℕ, squareWeight 2 n := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R, squareWeight 2 n := Finset.sum_le_sum (fun n hn => squarefreeAux_le_squareWeight n)
    _ ≤ _ := (summable_squareWeight 2).sum_le_tsum _ (fun n hn => squareWeight_nonneg 2 n)

/-- Uniform `O(log R)` bound, independent of the pre-sieve modulus. -/
theorem harmonicSum_le_constant_logScale (W R : ℕ) :
    harmonicSum W R ≤ (∑' n : ℕ, squareWeight 2 n) * logScale R := by
  classical
  let A := Finset.Ioc 0 R
  have hA : A = Finset.Icc 1 R := by
    ext n
    simp only [A, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hpoint : harmonicSum W R ≤ ∑ n ∈ A, (squarefreeAux * reciprocalAF) n := by
    unfold harmonicSum
    rw [hA]
    exact Finset.sum_le_sum (fun n hn => harmonicWeight_le_convolution W n)
  have hbox : (∑ n ∈ A, (squarefreeAux * reciprocalAF) n) ≤
      (∑ d ∈ A, squarefreeAux d) * (∑ m ∈ A, reciprocalAF m) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ x ∈ A.product A, squarefreeAux x.1 * reciprocalAF x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hnot
        exact mul_nonneg (squarefreeAux_nonneg _) (reciprocalAF_nonneg _)
      _ = _ := by rw [Finset.product_eq_sprod, Finset.sum_product, ← Finset.sum_mul_sum]
  have hs : (∑ d ∈ A, squarefreeAux d) ≤ ∑' n : ℕ, squareWeight 2 n := by
    rw [hA]
    exact squarefreeAux_sum_le R
  have hh : (∑ m ∈ A, reciprocalAF m) ≤ logScale R := by
    rw [hA]
    have heq : (∑ m ∈ Finset.Icc 1 R, reciprocalAF m) = (harmonic R : ℝ) := by
      simp [reciprocalAF, harmonic_eq_sum_Icc, one_div]
    rw [heq]
    exact harmonic_le_one_add_log R
  have hsum0 : 0 ≤ ∑ m ∈ A, reciprocalAF m := Finset.sum_nonneg (fun m hm => reciprocalAF_nonneg m)
  have hC0 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  calc
    _ ≤ (∑ d ∈ A, squarefreeAux d) * (∑ m ∈ A, reciprocalAF m) := hpoint.trans hbox
    _ ≤ (∑' n : ℕ, squareWeight 2 n) * (∑ m ∈ A, reciprocalAF m) := mul_le_mul_of_nonneg_right hs hsum0
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hC0

/-- Reciprocal-square totient weights are majorized by the summable
squarefree `4^ω(n)/n²` weight. -/
theorem edgeWeight_le_squareWeight (W n : ℕ) :
    edgeWeight W n ≤ squareWeight 4 n := by
  classical
  by_cases hsq : Squarefree n
  · have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
    have hratio := totient_ratio_le_two_pow_omega hn
    have hratio0 : 0 ≤ (n : ℝ) / (n.totient : ℝ) := by positivity
    have hpow : ((n : ℝ) / (n.totient : ℝ)) ^ 2 ≤ (((4 ^ ω n : ℕ) : ℝ)) := by
      calc
        _ ≤ ((((2 ^ ω n : ℕ) : ℝ))) ^ 2 := pow_le_pow_left₀ hratio0 hratio 2
        _ = _ := by
          norm_cast
          rw [← pow_mul, mul_comm (ω n) 2, pow_mul]
          norm_num
    have hbase : 1 / (n.totient : ℝ) ^ 2 ≤
        (((4 ^ ω n : ℕ) : ℝ)) / (n : ℝ) ^ 2 := by
      calc
        _ = (((n : ℝ) / (n.totient : ℝ)) ^ 2) / (n : ℝ) ^ 2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hpow (sq_nonneg _)
    by_cases hc : Nat.Coprime W n
    · change (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) ^ 2 else 0) ≤
        (if Squarefree n then (((4 ^ ω n : ℕ) : ℝ)) / (n : ℝ) ^ 2 else 0)
      rw [if_pos ⟨hsq, hc⟩, if_pos hsq]
      exact hbase
    · have he : edgeWeight W n = 0 := by
        unfold edgeWeight
        rw [if_neg (fun h => hc h.2)]
      rw [he]
      exact squareWeight_nonneg 4 n
  · have he : edgeWeight W n = 0 := by
      unfold edgeWeight
      rw [if_neg (fun h => hsq h.1)]
    rw [he]
    exact squareWeight_nonneg 4 n

/-- The total edge factor is bounded independently of `R` and `W`. -/
theorem edgeSum_le_constant (W R : ℕ) :
    edgeSum W R ≤ ∑' n : ℕ, squareWeight 4 n := by
  unfold edgeSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R, squareWeight 4 n :=
      Finset.sum_le_sum (fun n hn => edgeWeight_le_squareWeight W n)
    _ ≤ _ := (summable_squareWeight 4).sum_le_tsum _ (fun n hn => squareWeight_nonneg 4 n)

/-- Cauchy--Schwarz gives a quantitative squarefree divisor tail:
`∑_{D<n≤R}4^ω(n)/n² ≤ C/√D`. -/
theorem squareWeight_four_tail_le_sqrt {D R : ℕ} (hD : 0 < D) :
    (∑ n ∈ (Finset.Ioc D R).filter Squarefree, squareWeight 4 n) ≤
      Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ)) := by
  classical
  let T := (Finset.Ioc D R).filter Squarefree
  let f : ℕ → ℝ := fun n => (((4 ^ ω n : ℕ) : ℝ)) / (n : ℝ)
  let g : ℕ → ℝ := fun n => 1 / (n : ℝ)
  let C : ℝ := ∑' n : ℕ, squareWeight 16 n
  have hsum : (∑ n ∈ T, squareWeight 4 n) = ∑ n ∈ T, f n * g n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    simp only [squareWeight, hn'.2, if_true, f, g]
    ring
  have hf : (∑ n ∈ T, f n ^ 2) ≤ C := by
    have heq : (∑ n ∈ T, f n ^ 2) = ∑ n ∈ T, squareWeight 16 n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hsq := (Finset.mem_filter.mp hn).2
      simp only [squareWeight, hsq, if_true, f, div_pow]
      have hpow : ((((4 ^ ω n : ℕ) : ℝ))) ^ 2 = (((16 ^ ω n : ℕ) : ℝ)) := by
        norm_cast
        rw [← pow_mul, mul_comm (ω n) 2, pow_mul]
        norm_num
      rw [hpow]
    rw [heq]
    exact (summable_squareWeight 16).sum_le_tsum T (fun n hn => squareWeight_nonneg 16 n)
  have hg : (∑ n ∈ T, g n ^ 2) ≤ 1 / (D : ℝ) := by
    apply finite_square_tail_le_reciprocal D hD T
    intro n hn
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  have hC0 : 0 ≤ C := tsum_nonneg (squareWeight_nonneg 16)
  have hG0 : 0 ≤ ∑ n ∈ T, g n ^ 2 := Finset.sum_nonneg (fun n hn => sq_nonneg _)
  rw [hsum]
  calc
    _ ≤ Real.sqrt (∑ n ∈ T, f n ^ 2) * Real.sqrt (∑ n ∈ T, g n ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt T f g
    _ ≤ Real.sqrt C * Real.sqrt (1 / (D : ℝ)) := by
      exact mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := rfl

/-- The finite large-edge tail is uniformly `O(D⁻¹/²)` in `W,R`. -/
theorem edgeTail_le_sqrt {W D R : ℕ} (hD : 0 < D) :
    edgeTail W D R ≤
      Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ)) := by
  classical
  let T := (Finset.Ioc D R).filter Squarefree
  have hset : (Finset.Icc 1 R).filter (fun n => D < n ∧ Squarefree n) = T := by
    ext n
    simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hsq : Squarefree n <;> simp [hsq] <;> omega
  have hpoint : edgeTail W D R ≤
      ∑ n ∈ Finset.Icc 1 R, if D < n ∧ Squarefree n then squareWeight 4 n else 0 := by
    unfold edgeTail
    apply Finset.sum_le_sum
    intro n hn
    by_cases hdn : D < n <;> by_cases hsq : Squarefree n
    · simp only [hdn, hsq, true_and, if_true]
      exact edgeWeight_le_squareWeight W n
    · have he : edgeWeight W n = 0 := by
        unfold edgeWeight
        rw [if_neg (fun h => hsq h.1)]
      simp [hdn, hsq, he]
    · simp [hdn]
    · simp [hdn]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R, if D < n ∧ Squarefree n then squareWeight 4 n else 0 := hpoint
    _ = ∑ n ∈ T, squareWeight 4 n := by rw [← Finset.sum_filter, hset]
    _ ≤ _ := squareWeight_four_tail_le_sqrt hD

#print axioms edgeWeight_le_squareWeight
#print axioms edgeSum_le_constant
#print axioms squareWeight_four_tail_le_sqrt
#print axioms edgeTail_le_sqrt
#print axioms prime_ratio_factor_le_two
#print axioms totient_ratio_le_two_pow_omega
#print axioms sum_invPhi_divisors
#print axioms squarefreeAux_mul_reciprocal
#print axioms harmonicWeight_le_convolution
#print axioms squarefreeAux_sum_le
#print axioms harmonicSum_le_constant_logScale

end Maynard.TotientWeights
