import Submission.Maynard.PrimeDiagonal

/-!
# The prime-coordinate weighted Möbius divisor identity

For squarefree `n`, the multiplicative weight `μ(n)n/φ(n)` has divisor
sum `μ(n)/φ(n)`.  The relative divisor-interval version is the exact local
calculation behind Maynard's transformation from mass `y` variables to
prime-coordinate `y` variables.  These are finite identities.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.WeightedMobius

open Maynard.PrimeKernel

/-- Real-valued Möbius arithmetic function. -/
noncomputable def muAF : ArithmeticFunction ℝ :=
  ⟨fun n => ((μ n : ℤ) : ℝ), by simp⟩

theorem muAF_apply (n : ℕ) : muAF n = ((μ n : ℤ) : ℝ) := rfl

theorem muAF_multiplicative : muAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [muAF]
  · intro m n hm hn hcop
    change ((μ (m * n) : ℤ) : ℝ) = ((μ m : ℤ) : ℝ) * ((μ n : ℤ) : ℝ)
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop

/-- The multiplicative weight `μ(n)n/φ(n)`. -/
noncomputable def weightedMu : ArithmeticFunction ℝ :=
  ⟨fun n => ((μ n : ℤ) : ℝ) * (n : ℝ) / (n.totient : ℝ), by simp⟩

theorem weightedMu_apply (n : ℕ) :
    weightedMu n = ((μ n : ℤ) : ℝ) * (n : ℝ) / (n.totient : ℝ) := rfl

theorem weightedMu_multiplicative : weightedMu.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [weightedMu]
  · intro m n hm hn hcop
    have hmφ : (m.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)).ne'
    have hnφ : (n.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
    have hmu : ((μ (m * n) : ℤ) : ℝ) = ((μ m : ℤ) : ℝ) * ((μ n : ℤ) : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    simp only [weightedMu_apply, hmu, Nat.cast_mul, Nat.totient_mul hcop]
    field_simp

/-- The Euler factor needed for the weighted divisor sum. -/
theorem one_add_weightedMu_prime {p : ℕ} (hp : p.Prime) :
    1 + weightedMu p = muAF p / phiAF p := by
  have hφ : (p.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  have hφeq : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    norm_num
  simp only [weightedMu_apply, muAF_apply, phiAF_apply, ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_neg, Int.cast_one]
  field_simp
  rw [hφeq]
  ring

/-- The exact squarefree divisor sum of `μ(n)n/φ(n)`. -/
theorem sum_weightedMu_divisors {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, weightedMu d) =
      ((μ n : ℤ) : ℝ) / (n.totient : ℝ) := by
  rw [← weightedMu_multiplicative.prodPrimeFactors_one_add_of_squarefree hn]
  calc
    _ = ∏ p ∈ n.primeFactors, muAF p / phiAF p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact one_add_weightedMu_prime (Nat.prime_of_mem_primeFactors hp)
    _ = muAF n / phiAF n := by
      rw [Finset.prod_div_distrib,
        muAF_multiplicative.prod_primeFactors hn, phiAF_multiplicative.prod_primeFactors hn]
    _ = _ := rfl

/-- For a squarefree outer integer, the weighted Möbius sum on the divisor
interval `[u,r]` evaluates to `μ(r)u/φ(r)` when `u|r`, and to zero
otherwise. -/
theorem sum_weightedMu_divisor_interval {R r : ℕ}
    (hr : 0 < r) (hrR : r ≤ R) (hsq : Squarefree r) (u : ℕ) :
    (∑ d ∈ Finset.Icc 1 R,
      if u ∣ d ∧ d ∣ r then weightedMu d else 0) =
        if u ∣ r then ((μ r : ℤ) : ℝ) * (u : ℝ) / (r.totient : ℝ) else 0 := by
  classical
  by_cases hur : u ∣ r
  · rw [if_pos hur]
    have hu : 0 < u := Nat.pos_of_dvd_of_pos hur hr
    let q := r / u
    have hmul : u * q = r := Nat.mul_div_cancel' hur
    have hq : 0 < q := by
      have : 0 < u * q := by rw [hmul]; exact hr
      exact Nat.pos_of_mul_pos_left this
    have hbij :
        (∑ d ∈ (Finset.Icc 1 R).filter (fun d => u ∣ d ∧ d ∣ r), weightedMu d) =
          ∑ s ∈ q.divisors, weightedMu (u * s) := by
      apply Finset.sum_bij (fun d hd => d / u)
      · intro d hd
        have hd' := (Finset.mem_filter.mp hd).2
        apply Nat.mem_divisors.mpr
        refine ⟨?_, hq.ne'⟩
        exact (Nat.dvd_div_iff_mul_dvd hur).2 (by
          rw [Nat.mul_div_cancel' hd'.1]; exact hd'.2)
      · intro d hd e he hde
        have hd' := (Finset.mem_filter.mp hd).2.1
        have he' := (Finset.mem_filter.mp he).2.1
        calc
          d = u * (d / u) := (Nat.mul_div_cancel' hd').symm
          _ = u * (e / u) := by rw [hde]
          _ = e := Nat.mul_div_cancel' he'
      · intro s hs
        have hs' := (Nat.mem_divisors.mp hs).1
        have hds : u * s ∣ r := by
          rw [← hmul]
          exact Nat.mul_dvd_mul_left u hs'
        refine ⟨u * s, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.dvd_mul_right u s, hds⟩
          · exact Nat.pos_of_dvd_of_pos hds hr
          · exact (Nat.le_of_dvd hr hds).trans hrR
        · exact Nat.mul_div_cancel_left s hu
      · intro d hd
        have hd' := (Finset.mem_filter.mp hd).2.1
        rw [Nat.mul_div_cancel' hd']
    have hfactor : ∀ s ∈ q.divisors, weightedMu (u * s) = weightedMu u * weightedMu s := by
      intro s hs
      have hs' := (Nat.mem_divisors.mp hs).1
      have hds : u * s ∣ r := by
        rw [← hmul]
        exact Nat.mul_dvd_mul_left u hs'
      have hc : Nat.Coprime u s := Nat.coprime_of_squarefree_mul
        (Squarefree.squarefree_of_dvd hds hsq)
      exact weightedMu_multiplicative.map_mul_of_coprime hc
    have hfacsum : (∑ s ∈ q.divisors, weightedMu (u * s)) =
        weightedMu u * (∑ s ∈ q.divisors, weightedMu s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hfactor
    have hqsq : Squarefree q := Squarefree.squarefree_of_dvd (dvd_mul_left q u |>.trans (by rw [hmul])) hsq
    have hcop : Nat.Coprime u q := Nat.coprime_of_squarefree_mul (hmul ▸ hsq)
    have hmu : ((μ r : ℤ) : ℝ) = ((μ u : ℤ) : ℝ) * ((μ q : ℤ) : ℝ) := by
      rw [← hmul]
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have hphi : (r.totient : ℝ) = (u.totient : ℝ) * (q.totient : ℝ) := by
      rw [← hmul, Nat.totient_mul hcop, Nat.cast_mul]
    rw [← Finset.sum_filter, hbij, hfacsum, sum_weightedMu_divisors hqsq,
      weightedMu_apply, hmu, hphi]
    ring
  · rw [if_neg hur]
    apply Finset.sum_eq_zero
    intro d hd
    have hno : ¬ (u ∣ d ∧ d ∣ r) := fun h => hur (h.1.trans h.2)
    simp [hno]

#print axioms muAF_multiplicative
#print axioms weightedMu_multiplicative
#print axioms sum_weightedMu_divisors
#print axioms sum_weightedMu_divisor_interval

end Maynard.WeightedMobius
