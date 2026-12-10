import Submission.GeneralRootMean
import Submission.PolynomialGrowth

/-!
# Negligibility of the middle divisor sum in degree at most two

For `v n = (f.eval (n : ℤ)).toNat`, a quadratic upper bound gives the finite
estimate `DivisorReduction.middleSum v N ≤ PolynomialCongruences.rootSum f (4*A*N)`.
Indeed, both members of a middle pair exceed `N`, so each lies in `(N, 4*A*N]`.
For a modulus `q > N`, the input interval `1, ..., N` contains at most one
complete set of residues, and thus at most `rootCount f q` roots.

An eventual linear bound on the ordinary root sum makes this estimate
negligible after division by `N * log N`. In particular, an ordinary root mean
suffices for every polynomial of degree at most two. `GeneralRootMean` supplies
the mean for irreducible polynomials of positive degree.

No positivity hypothesis on polynomial values is needed: nonpositive values
have natural part zero, whose divisor set is empty. All finite estimates also
hold at `N = 0`; the input sums start at one, so the value at input zero is
never included. Cancellation in the limit proof is restricted to `N ≥ 2`.
This module neither imports `Submission.Spec` nor estimates the overlap term.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace Erdos975.QuadraticMiddle

open PolynomialCongruences

/-- A product bound puts every middle divisor in a fixed band. This also holds
at cutoff zero, since the product bound then forces the divisor set to be empty. -/
theorem middleCount_le_bandCount (m N B : ℕ) (hm : m ≤ B * N) :
    DivisorReduction.middleCount m N ≤ DivisorReduction.bandCount m N B := by
  apply Finset.card_le_card
  intro d hd
  simp only [Finset.mem_filter] at hd ⊢
  refine ⟨hd.1, hd.2.1, ?_⟩
  have hprod : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
  have hmul : d * N < m := by
    rw [← hprod]
    exact Nat.mul_lt_mul_of_pos_left hd.2.2 (Nat.pos_of_mem_divisors hd.1)
  exact (Nat.lt_of_mul_lt_mul_right (hmul.trans_le hm)).le

/-- Taking the natural part of an integer can only remove divisors from an
integer-congruence count, even at negative and zero values. -/
theorem bandCount_le_congruenceCount (z : ℤ) (N B : ℕ) :
    DivisorReduction.bandCount z.toNat N B ≤
      ((Ioc N B).filter fun q : ℕ => (q : ℤ) ∣ z).card := by
  by_cases hz : 0 < z
  · apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
    exact ⟨hq.2, (dvd_toNat_iff z q hz.le).mp (Nat.dvd_of_mem_divisors hq.1)⟩
  · have hz' : z.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hz)
    simp [hz', DivisorReduction.bandCount]

/-- Divisors above the input endpoint cost at most one ordinary root sum.
The input interval has length `N`, strictly less than every modulus in the band. -/
theorem sum_bandCount_le_rootSum (f : Polynomial ℤ) (N B : ℕ) :
    (∑ n ∈ Icc 1 N, (DivisorReduction.bandCount (f.eval (n : ℤ)).toNat N B : ℝ)) ≤
      rootSum f B := by
  have hsum : (∑ n ∈ Icc 1 N, DivisorReduction.bandCount (f.eval (n : ℤ)).toNat N B) ≤
      ∑ q ∈ Ioc N B, ((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N,
          ((Ioc N B).filter fun q : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card :=
        Finset.sum_le_sum fun n _ => bandCount_le_congruenceCount (f.eval (n : ℤ)) N B
      _ = _ := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
  calc
    _ ≤ ∑ q ∈ Ioc N B,
        (((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card : ℝ) := by
      exact_mod_cast hsum
    _ ≤ ∑ q ∈ Ioc N B, (rootCount f q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hcount : ((Icc 1 N).filter fun n : ℕ => (q : ℤ) ∣ f.eval (n : ℤ)).card ≤
          rootCount f q := by
        simpa only [intervalCount, Nat.add_comm 1, Finset.Ico_add_one_right_eq_Icc] using
          intervalCount_le_rootCount f q 1 N (Finset.mem_Ioc.mp hq).1.le
      exact_mod_cast hcount
    _ ≤ rootSum f B := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
        omega
      · intro q _ _
        positivity

/-- A uniform product bound on the finite input interval bounds the middle sum
by a single root sum. No sign, degree, or irreducibility assumption is used. -/
theorem middleSum_le_rootSum (f : Polynomial ℤ) (N B : ℕ)
    (hbound : ∀ n ∈ Icc 1 N, (f.eval (n : ℤ)).toNat ≤ B * N) :
    DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N ≤ rootSum f B := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        (DivisorReduction.bandCount (f.eval (n : ℤ)).toNat N B : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast middleCount_le_bandCount _ N B (hbound n hn)
    _ ≤ rootSum f B := sum_bandCount_le_rootSum f N B

/-- The finite quadratic estimate, including the empty endpoint `N = 0`. -/
theorem middleSum_le_rootSum_of_quadratic_bound (f : Polynomial ℤ) (A : ℕ)
    (hbound : ∀ n : ℕ, (f.eval (n : ℤ)).toNat ≤ A * (n + 1) ^ 2) (N : ℕ) :
    DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N ≤
      rootSum f (4 * A * N) := by
  apply middleSum_le_rootSum
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hsq : (n + 1) ^ 2 ≤ (2 * N) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc
    (f.eval (n : ℤ)).toNat ≤ A * (n + 1) ^ 2 := hbound n
    _ ≤ A * (2 * N) ^ 2 := Nat.mul_le_mul_left A hsq
    _ = (4 * A * N) * N := by ring

/-- Every integer polynomial of degree at most two has the finite middle-sum
bound with a fixed positive natural constant, without any positivity condition. -/
theorem exists_middleSum_le_rootSum (f : Polynomial ℤ) (hdeg : f.natDegree ≤ 2) :
    ∃ A : ℕ, 0 < A ∧ ∀ N : ℕ,
      DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N ≤
        rootSum f (4 * A * N) := by
  obtain ⟨A, hA, hbound⟩ := PolynomialGrowth.exists_quadratic_bound f hdeg
  exact ⟨A, hA, middleSum_le_rootSum_of_quadratic_bound f A hbound⟩

/-- Quadratic upper growth and an eventual linear ordinary-root bound suffice
for negligibility of the middle sum. No positivity of polynomial values is needed. -/
theorem middleSum_tendsto_zero_of_growth_and_rootBound (f : Polynomial ℤ) (A : ℕ)
    (K : ℝ) (hA : 0 < A)
    (hbound : ∀ n : ℕ, (f.eval (n : ℤ)).toNat ≤ A * (n + 1) ^ 2)
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ K * (N : ℝ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  have hscale : Tendsto (fun N : ℕ => 4 * A * N) atTop atTop :=
    tendsto_atTop_mono (fun N : ℕ => Nat.le_mul_of_pos_left N (by omega : 0 < 4 * A))
      tendsto_id
  have hroot' : ∀ᶠ N : ℕ in atTop,
      rootSum f (4 * A * N) ≤ K * ((4 * A * N : ℕ) : ℝ) := hscale.eventually hroot
  have hup : Tendsto (fun N : ℕ => (K * (4 * A : ℕ)) / Real.log (N : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop RootMean.tendsto_log_nat_atTop
  apply squeeze_zero' _ _ hup
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    apply div_nonneg
    · unfold DivisorReduction.middleSum
      positivity
    · exact mul_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  · filter_upwards [hroot', eventually_ge_atTop (2 : ℕ)] with N hr hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    calc
      _ ≤ (K * ((4 * A * N : ℕ) : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right
          ((middleSum_le_rootSum_of_quadratic_bound f A hbound N).trans hr)
          (mul_pos hNpos hlogpos).le
      _ = (K * (4 * A : ℕ)) / Real.log (N : ℝ) := by
        push_cast
        field_simp

/-- Conditional quadratic middle-sum theorem: an ordinary root mean and degree
at most two suffice. In particular, eventual positivity is not an assumption. -/
theorem middleSum_tendsto_zero_of_rootMean (f : Polynomial ℤ) (κ : ℝ)
    (hdeg : f.natDegree ≤ 2)
    (hmean : Tendsto (fun N : ℕ => rootSum f N / (N : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨A, hA, hbound⟩ := PolynomialGrowth.exists_quadratic_bound f hdeg
  obtain ⟨K, _, hroot⟩ := RootMean.rootSum_eventually_le_linear_of_rootMean f κ hmean
  exact middleSum_tendsto_zero_of_growth_and_rootBound f A K hA hbound hroot

/-- Unconditional middle-sum negligibility for every positive-degree irreducible
integer polynomial of degree at most two, including nonpositive values. -/
theorem middleSum_tendsto_zero_of_irreducible (f : Polynomial ℤ) (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) (hquad : f.natDegree ≤ 2) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  obtain ⟨κ, _, hmean⟩ := PolynomialRootMean.exists_pos_rootMean_of_irreducible f hf hdeg
  exact middleSum_tendsto_zero_of_rootMean f κ hquad hmean

/-- In particular, every irreducible integer quadratic has negligible middle sum;
there is no assumption on its leading coefficient or on the signs of its values. -/
theorem middleSum_tendsto_zero_of_irreducible_quadratic (f : Polynomial ℤ)
    (hf : Irreducible f) (hdeg : f.natDegree = 2) :
    Tendsto (fun N : ℕ =>
      DivisorReduction.middleSum (fun n => (f.eval (n : ℤ)).toNat) N /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) :=
  middleSum_tendsto_zero_of_irreducible f hf (by omega) hdeg.le

end Erdos975.QuadraticMiddle
