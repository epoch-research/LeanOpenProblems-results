import Submission.Maynard.PrimeGWeights

/-!
# Sharp-order sums for `n/φ(n)²`

For squarefree `n`, the weight `n/φ(n)²` is exactly a Dirichlet convolution
of the square-reciprocal and reciprocal totient weights.  Hence its sum is
`O(log R)`.  Its square is bounded by the summable squarefree divisor weight
`16^ω(n)/n²`, and its large tail is `O(D⁻¹/²)`.  All bounds are uniform in
the wheel and use only elementary divisor estimates.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.PrimeBWeights

open Maynard.PrimeGWeights Maynard.CollisionBudget Maynard.TotientWeights
open GPY.DivisorSquareTail GPY.PrimeVariationSums GPY.ScaleBounds

/-- The squarefree, wheel-coprime `n/φ(n)²` weight. -/
noncomputable def BWeight (W n : ℕ) : ℝ := by
  classical
  exact if Squarefree n ∧ Nat.Coprime W n then B n else 0

/-- Its square, used for a directed collision edge. -/
noncomputable def BSquareWeight (W n : ℕ) : ℝ := by
  classical
  exact if Squarefree n ∧ Nat.Coprime W n then B n ^ 2 else 0

theorem BWeight_nonneg (W n : ℕ) : 0 ≤ BWeight W n := by
  unfold BWeight
  split_ifs <;> simp [B_nonneg]

theorem BSquareWeight_nonneg (W n : ℕ) : 0 ≤ BSquareWeight W n := by
  unfold BSquareWeight
  split_ifs <;> positivity

theorem BWeight_one (W : ℕ) : BWeight W 1 = 1 := by
  simp [BWeight, B_one, squarefree_one, Nat.coprime_one_right]

theorem BSquareWeight_one (W : ℕ) : BSquareWeight W 1 = 1 := by
  simp [BSquareWeight, B_one, squarefree_one, Nat.coprime_one_right]

noncomputable def BSum (W R : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 R, BWeight W n
noncomputable def BSquareSum (W R : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 R, BSquareWeight W n
noncomputable def BSquareTail (W D R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, if D < n then BSquareWeight W n else 0

theorem BSum_nonneg (W R : ℕ) : 0 ≤ BSum W R :=
  Finset.sum_nonneg (fun n hn => BWeight_nonneg W n)

theorem BSquareSum_nonneg (W R : ℕ) : 0 ≤ BSquareSum W R :=
  Finset.sum_nonneg (fun n hn => BSquareWeight_nonneg W n)

theorem BSquareTail_nonneg (W D R : ℕ) : 0 ≤ BSquareTail W D R := by
  unfold BSquareTail
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> simp [BSquareWeight_nonneg]

theorem one_le_BSquareSum {W R : ℕ} (hR : 1 ≤ R) : 1 ≤ BSquareSum W R := by
  have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  have hh := Finset.single_le_sum (fun n hn => BSquareWeight_nonneg W n) h1
  simpa [BSquareSum, BSquareWeight_one] using hh

/-- The unrestricted squarefree reciprocal-totient and squared weights as
arithmetic functions. -/
noncomputable def sfHarmonicAF : ArithmeticFunction ℝ :=
  ⟨fun n => harmonicWeight 1 n, by simp [harmonicWeight]⟩

noncomputable def sfEdgeAF : ArithmeticFunction ℝ :=
  ⟨fun n => edgeWeight 1 n, by simp [edgeWeight]⟩

theorem sfHarmonicAF_nonneg (n : ℕ) : 0 ≤ sfHarmonicAF n := harmonicWeight_nonneg _ _
theorem sfEdgeAF_nonneg (n : ℕ) : 0 ≤ sfEdgeAF n := edgeWeight_nonneg _ _

/-- On a squarefree integer the `B` weight is exactly the convolution of
one squared and one ordinary reciprocal-totient weight. -/
theorem sfEdge_mul_sfHarmonic {n : ℕ} (hsq : Squarefree n) :
    (sfEdgeAF * sfHarmonicAF) n = B n := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have hφn : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d m => sfEdgeAF d * sfHarmonicAF m)]
  calc
    _ = ∑ d ∈ n.divisors, (1 / (d.totient : ℝ)) * (1 / (n.totient : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdn := (Nat.mem_divisors.mp hd).1
      have hdsq := Squarefree.squarefree_of_dvd hdn hsq
      have hqdiv := Nat.div_dvd_of_dvd hdn
      have hqsq := Squarefree.squarefree_of_dvd hqdiv hsq
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hc : Nat.Coprime d (n / d) := by
        apply Nat.coprime_of_squarefree_mul
        simpa [hmul] using hsq
      have hφ : (n.totient : ℝ) = (d.totient : ℝ) * ((n / d).totient : ℝ) := by
        exact_mod_cast (show n.totient = d.totient * (n / d).totient from by
          calc
            n.totient = (d * (n / d)).totient := congrArg Nat.totient hmul.symm
            _ = _ := Nat.totient_mul hc)
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hqpos : 0 < n / d := Nat.pos_of_dvd_of_pos hqdiv hn
      have hφd : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hdpos).ne'
      have hφq : ((n / d).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hqpos).ne'
      change (if Squarefree d ∧ Nat.Coprime 1 d then 1 / (d.totient : ℝ) ^ 2 else 0) *
        (if Squarefree (n / d) ∧ Nat.Coprime 1 (n / d) then
          1 / ((n / d).totient : ℝ) else 0) = _
      rw [if_pos ⟨hdsq, Nat.coprime_one_left d⟩,
        if_pos ⟨hqsq, Nat.coprime_one_left (n / d)⟩, hφ]
      field_simp
    _ = (∑ d ∈ n.divisors, 1 / (d.totient : ℝ)) * (1 / (n.totient : ℝ)) := by
      rw [Finset.sum_mul]
    _ = _ := by
      rw [sum_invPhi_divisors hsq]
      unfold B
      field_simp

/-- The wheel-restricted `B` weight is bounded by a nonnegative convolution. -/
theorem BWeight_le_convolution (W n : ℕ) :
    BWeight W n ≤ (sfEdgeAF * sfHarmonicAF) n := by
  classical
  by_cases hsq : Squarefree n
  · rw [sfEdge_mul_sfHarmonic hsq]
    by_cases hc : Nat.Coprime W n
    · change (if Squarefree n ∧ Nat.Coprime W n then B n else 0) ≤ B n
      rw [if_pos ⟨hsq, hc⟩]
    · change (if Squarefree n ∧ Nat.Coprime W n then B n else 0) ≤ B n
      rw [if_neg (fun h => hc h.2)]
      exact B_nonneg n
  · have hnonneg : 0 ≤ (sfEdgeAF * sfHarmonicAF) n := by
      rw [ArithmeticFunction.mul_apply]
      exact Finset.sum_nonneg (fun a ha => mul_nonneg (sfEdgeAF_nonneg _) (sfHarmonicAF_nonneg _))
    simpa [BWeight, hsq] using hnonneg

/-- The elementary sharp-order `O(log R)` bound for the scalar `B` sum. -/
theorem BSum_le_constant_logScale (W R : ℕ) :
    BSum W R ≤ (∑' n : ℕ, squareWeight 4 n) *
      (∑' n : ℕ, squareWeight 2 n) * logScale R := by
  classical
  let A := Finset.Ioc 0 R
  have hA : A = Finset.Icc 1 R := by
    ext n
    simp only [A, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hpoint : BSum W R ≤ ∑ n ∈ A, (sfEdgeAF * sfHarmonicAF) n := by
    unfold BSum
    rw [hA]
    exact Finset.sum_le_sum (fun n hn => BWeight_le_convolution W n)
  have hbox : (∑ n ∈ A, (sfEdgeAF * sfHarmonicAF) n) ≤
      (∑ d ∈ A, sfEdgeAF d) * (∑ m ∈ A, sfHarmonicAF m) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ x ∈ A.product A, sfEdgeAF x.1 * sfHarmonicAF x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hnot
        exact mul_nonneg (sfEdgeAF_nonneg _) (sfHarmonicAF_nonneg _)
      _ = _ := by rw [Finset.product_eq_sprod, Finset.sum_product, ← Finset.sum_mul_sum]
  have he : (∑ d ∈ A, sfEdgeAF d) ≤ ∑' n : ℕ, squareWeight 4 n := by
    rw [hA]
    exact edgeSum_le_constant 1 R
  have hh : (∑ m ∈ A, sfHarmonicAF m) ≤
      (∑' n : ℕ, squareWeight 2 n) * logScale R := by
    rw [hA]
    exact harmonicSum_le_constant_logScale 1 R
  have hh0 : 0 ≤ ∑ m ∈ A, sfHarmonicAF m :=
    Finset.sum_nonneg (fun m hm => sfHarmonicAF_nonneg m)
  have hc4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  calc
    _ ≤ (∑ d ∈ A, sfEdgeAF d) * (∑ m ∈ A, sfHarmonicAF m) := hpoint.trans hbox
    _ ≤ (∑' n : ℕ, squareWeight 4 n) * (∑ m ∈ A, sfHarmonicAF m) :=
      mul_le_mul_of_nonneg_right he hh0
    _ ≤ (∑' n : ℕ, squareWeight 4 n) *
        ((∑' n : ℕ, squareWeight 2 n) * logScale R) := mul_le_mul_of_nonneg_left hh hc4
    _ = _ := by ring

/-- The square of the `B` weight is dominated by `16^ω(n)/n²`. -/
theorem BSquareWeight_le_squareWeight (W n : ℕ) :
    BSquareWeight W n ≤ squareWeight 16 n := by
  classical
  by_cases hsq : Squarefree n
  · have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hφ : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
    have hratio := totient_ratio_le_two_pow_omega hn
    have hratio0 : 0 ≤ (n : ℝ) / (n.totient : ℝ) := by positivity
    have hpow : ((n : ℝ) / (n.totient : ℝ)) ^ 4 ≤ (((16 ^ ω n : ℕ) : ℝ)) := by
      calc
        _ ≤ ((((2 ^ ω n : ℕ) : ℝ))) ^ 4 := pow_le_pow_left₀ hratio0 hratio 4
        _ = _ := by
          norm_cast
          rw [← pow_mul, mul_comm (ω n) 4, pow_mul]
          norm_num
    have hbase : B n ^ 2 ≤ (((16 ^ ω n : ℕ) : ℝ)) / (n : ℝ) ^ 2 := by
      calc
        _ = (((n : ℝ) / (n.totient : ℝ)) ^ 4) / (n : ℝ) ^ 2 := by
          unfold B
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hpow (sq_nonneg _)
    by_cases hc : Nat.Coprime W n
    · change (if Squarefree n ∧ Nat.Coprime W n then B n ^ 2 else 0) ≤
        (if Squarefree n then (((16 ^ ω n : ℕ) : ℝ)) / (n : ℝ) ^ 2 else 0)
      rw [if_pos ⟨hsq, hc⟩, if_pos hsq]
      exact hbase
    · have he : BSquareWeight W n = 0 := by
        unfold BSquareWeight
        rw [if_neg (fun h => hc h.2)]
      rw [he]
      exact squareWeight_nonneg 16 n
  · have he : BSquareWeight W n = 0 := by
      unfold BSquareWeight
      rw [if_neg (fun h => hsq h.1)]
    rw [he]
    exact squareWeight_nonneg 16 n

theorem BSquareSum_le_constant (W R : ℕ) :
    BSquareSum W R ≤ ∑' n : ℕ, squareWeight 16 n := by
  unfold BSquareSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R, squareWeight 16 n :=
      Finset.sum_le_sum (fun n hn => BSquareWeight_le_squareWeight W n)
    _ ≤ _ := (summable_squareWeight 16).sum_le_tsum _ (fun n hn => squareWeight_nonneg 16 n)

/-- A Cauchy--Schwarz tail bound for any squarefree divisor weight. -/
theorem squareWeight_tail_le_sqrt (A : ℕ) {D R : ℕ} (hD : 0 < D) :
    (∑ n ∈ (Finset.Ioc D R).filter Squarefree, squareWeight A n) ≤
      Real.sqrt (∑' n : ℕ, squareWeight (A ^ 2) n) * Real.sqrt (1 / (D : ℝ)) := by
  classical
  let T := (Finset.Ioc D R).filter Squarefree
  let f : ℕ → ℝ := fun n => (((A ^ ω n : ℕ) : ℝ)) / (n : ℝ)
  let g : ℕ → ℝ := fun n => 1 / (n : ℝ)
  let C : ℝ := ∑' n : ℕ, squareWeight (A ^ 2) n
  have hsum : (∑ n ∈ T, squareWeight A n) = ∑ n ∈ T, f n * g n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    simp only [squareWeight, hn'.2, if_true, f, g]
    ring
  have hf : (∑ n ∈ T, f n ^ 2) ≤ C := by
    have heq : (∑ n ∈ T, f n ^ 2) = ∑ n ∈ T, squareWeight (A ^ 2) n := by
      apply Finset.sum_congr rfl
      intro n hn
      have hsq := (Finset.mem_filter.mp hn).2
      simp only [squareWeight, hsq, if_true, f, div_pow]
      have hpow : ((((A ^ ω n : ℕ) : ℝ))) ^ 2 = ((((A ^ 2) ^ ω n : ℕ) : ℝ)) := by
        norm_cast
        rw [← pow_mul, mul_comm (ω n) 2, pow_mul]
      rw [hpow]
    rw [heq]
    exact (summable_squareWeight (A ^ 2)).sum_le_tsum T (fun n hn => squareWeight_nonneg _ n)
  have hg : (∑ n ∈ T, g n ^ 2) ≤ 1 / (D : ℝ) := by
    apply finite_square_tail_le_reciprocal D hD T
    intro n hn
    exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  rw [hsum]
  calc
    _ ≤ Real.sqrt (∑ n ∈ T, f n ^ 2) * Real.sqrt (∑ n ∈ T, g n ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt T f g
    _ ≤ Real.sqrt C * Real.sqrt (1 / (D : ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := rfl

/-- Large-edge tail for the squared `B` weight. -/
theorem BSquareTail_le_sqrt {W D R : ℕ} (hD : 0 < D) :
    BSquareTail W D R ≤
      Real.sqrt (∑' n : ℕ, squareWeight 256 n) * Real.sqrt (1 / (D : ℝ)) := by
  classical
  let T := (Finset.Ioc D R).filter Squarefree
  have hset : (Finset.Icc 1 R).filter (fun n => D < n ∧ Squarefree n) = T := by
    ext n
    simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hsq : Squarefree n <;> simp [hsq] <;> omega
  have hpoint : BSquareTail W D R ≤
      ∑ n ∈ Finset.Icc 1 R, if D < n ∧ Squarefree n then squareWeight 16 n else 0 := by
    unfold BSquareTail
    apply Finset.sum_le_sum
    intro n hn
    by_cases hdn : D < n <;> by_cases hsq : Squarefree n
    · simp only [hdn, hsq, true_and, if_true]
      exact BSquareWeight_le_squareWeight W n
    · have he : BSquareWeight W n = 0 := by
        unfold BSquareWeight
        rw [if_neg (fun h => hsq h.1)]
      simp [hdn, hsq, he]
    · simp [hdn]
    · simp [hdn]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R, if D < n ∧ Squarefree n then squareWeight 16 n else 0 := hpoint
    _ = ∑ n ∈ T, squareWeight 16 n := by rw [← Finset.sum_filter, hset]
    _ ≤ _ := by simpa using squareWeight_tail_le_sqrt 16 (R := R) hD

#print axioms sfEdge_mul_sfHarmonic
#print axioms BWeight_le_convolution
#print axioms BSum_le_constant_logScale
#print axioms BSquareWeight_le_squareWeight
#print axioms BSquareSum_le_constant
#print axioms squareWeight_tail_le_sqrt
#print axioms BSquareTail_le_sqrt

end Maynard.PrimeBWeights
