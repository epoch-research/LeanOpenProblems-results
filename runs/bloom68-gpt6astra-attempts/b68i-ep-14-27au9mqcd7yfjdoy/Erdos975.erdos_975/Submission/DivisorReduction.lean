import Mathlib

/-!
Finite and limit-theoretic reductions for Erdős 975.
This file does not import Submission.Spec and does not claim the open asymptotic.
No polynomial root-count mean or balanced-divisor convergence is assumed as an axiom.
-/

open Filter Finset
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975.DivisorReduction

/-- Divisors at most the input cutoff. -/
def smallCount (m B : ℕ) : ℕ :=
  (m.divisors.filter fun d => d ≤ B).card

/-- Divisor pairs whose two members are both at most the cutoff. -/
def overlapCount (m B : ℕ) : ℕ :=
  (m.divisors.filter fun d => d ≤ B ∧ m / d ≤ B).card

/-- Ordered divisor pairs whose two members are both above the cutoff. -/
def middleCount (m B : ℕ) : ℕ :=
  (m.divisors.filter fun d => B < d ∧ B < m / d).card

/-- An exact decomposition, valid even at `m = 0` with mathlib's divisor convention. -/
theorem pairing_count (m B : ℕ) :
    σ 0 m + overlapCount m B = 2 * smallCount m B + middleCount m B := by
  have hpoint (d : ℕ) :
      (1 : ℕ) + (if d ≤ B ∧ m / d ≤ B then 1 else 0) =
        (if d ≤ B then 1 else 0) + (if m / d ≤ B then 1 else 0) +
          (if B < d ∧ B < m / d then 1 else 0) := by
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl (fun d (_ : d ∈ m.divisors) => hpoint d)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hswap :
      (∑ d ∈ m.divisors, if m / d ≤ B then (1 : ℕ) else 0) =
        ∑ d ∈ m.divisors, if d ≤ B then (1 : ℕ) else 0 :=
    Nat.sum_div_divisors m (fun d => if d ≤ B then (1 : ℕ) else 0)
  rw [hswap] at hsum
  simp only [ArithmeticFunction.sigma_zero_apply, smallCount, overlapCount,
    middleCount, Finset.card_filter]
  omega

/-- The overlap is supported on values at most the square of the cutoff. -/
theorem overlapCount_eq_zero {m B : ℕ} (h : B * B < m) : overlapCount m B = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro d hd hboth
  have hprod : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hbound := Nat.mul_le_mul hboth.1 hboth.2
  omega

/-- Balanced divisor pairs require a value above the square of the cutoff. -/
theorem middleCount_eq_zero {m B : ℕ} (h : m ≤ B * B) : middleCount m B = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro d hd hboth
  have hprod : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  nlinarith [hboth.1, hboth.2]

noncomputable def tauSum (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (σ 0 (a n) : ℝ)

noncomputable def smallSum (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (smallCount (a n) N : ℝ)

noncomputable def overlapSum (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (overlapCount (a n) N : ℝ)

noncomputable def middleSum (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (middleCount (a n) N : ℝ)

/-- The pointwise identity summed over inputs. -/
theorem sum_pairing (a : ℕ → ℕ) (N : ℕ) :
    tauSum a N + overlapSum a N = 2 * smallSum a N + middleSum a N := by
  unfold tauSum overlapSum smallSum middleSum
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  exact_mod_cast pairing_count (a n) N

/-- Division preserves the decomposition, including the zero-denominator convention. -/
theorem normalized_pairing (a : ℕ → ℕ) (N : ℕ) :
    tauSum a N / ((N : ℝ) * Real.log N) =
      2 * (smallSum a N / ((N : ℝ) * Real.log N)) +
        middleSum a N / ((N : ℝ) * Real.log N) -
          overlapSum a N / ((N : ℝ) * Real.log N) := by
  have h := congrArg (fun x : ℝ => x / ((N : ℝ) * Real.log N)) (sum_pairing a N)
  simp only [add_div, mul_div_assoc] at h
  linarith

/-- Once the small-divisor term and overlap are evaluated, the original limit exists
exactly when the balanced-divisor limit exists. These analytic hypotheses are explicit
arguments, not unproved axioms or a proof of the general polynomial case. -/
theorem limit_iff_middle (a : ℕ → ℕ) (κ c : ℝ)
    (hsmall : Tendsto (fun N : ℕ => smallSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 κ))
    (hoverlap : Tendsto (fun N : ℕ => overlapSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => tauSum a N / ((N : ℝ) * Real.log N)) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ => middleSum a N / ((N : ℝ) * Real.log N))
        atTop (𝓝 (c - 2 * κ)) := by
  have hmiddle (N : ℕ) :
      middleSum a N / ((N : ℝ) * Real.log N) =
        tauSum a N / ((N : ℝ) * Real.log N) +
          overlapSum a N / ((N : ℝ) * Real.log N) -
            2 * (smallSum a N / ((N : ℝ) * Real.log N)) := by
    linarith [normalized_pairing a N]
  constructor
  · intro htotal
    have h := (htotal.add hoverlap).sub (hsmall.const_mul 2)
    simpa only [add_zero, ← hmiddle] using h
  · intro hbalanced
    have h := ((hsmall.const_mul 2).add hbalanced).sub hoverlap
    have hc : 2 * κ + (c - 2 * κ) - 0 = c := by ring
    rw [hc] at h
    apply h.congr
    intro N
    exact (normalized_pairing a N).symm

/-- Any finite balanced-divisor limit is nonnegative. -/
theorem middle_limit_nonneg (a : ℕ → ℕ) (L : ℝ)
    (h : Tendsto (fun N : ℕ => middleSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 L)) : 0 ≤ L := by
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 1] with N hN
  apply div_nonneg
  · unfold middleSum
    positivity
  · exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast hN))

/-- With a positive small-divisor constant, existence of a finite balanced-divisor
limit is exactly the required existence of a positive total limit. -/
theorem exists_positive_limit_iff_middle (a : ℕ → ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hsmall : Tendsto (fun N : ℕ => smallSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 κ))
    (hoverlap : Tendsto (fun N : ℕ => overlapSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 0)) :
    (∃ c > (0 : ℝ),
      Tendsto (fun N : ℕ => tauSum a N / ((N : ℝ) * Real.log N)) atTop (𝓝 c)) ↔
      ∃ L : ℝ, Tendsto (fun N : ℕ => middleSum a N / ((N : ℝ) * Real.log N))
        atTop (𝓝 L) := by
  constructor
  · rintro ⟨c, _, hc⟩
    exact ⟨c - 2 * κ, (limit_iff_middle a κ c hsmall hoverlap).mp hc⟩
  · rintro ⟨L, hL⟩
    refine ⟨2 * κ + L, ?_, ?_⟩
    · linarith [middle_limit_nonneg a L hL]
    · apply (limit_iff_middle a κ (2 * κ + L) hsmall hoverlap).mpr
      have hc : 2 * κ + L - 2 * κ = L := by ring
      rw [hc]
      exact hL

/-- Divisors in a prescribed half-open band. -/
def bandCount (m A B : ℕ) : ℕ :=
  (m.divisors.filter fun d => A < d ∧ d ≤ B).card

/-- Increasing the cutoff can only remove balanced pairs. -/
theorem middleCount_antitone (m : ℕ) : Antitone (middleCount m) := by
  intro A B hAB
  apply Finset.card_le_card
  intro d hd
  simp only [Finset.mem_filter] at *
  exact ⟨hd.1, lt_of_le_of_lt hAB hd.2.1, lt_of_le_of_lt hAB hd.2.2⟩

/-- Every removed pair has at least one factor in the intervening band. -/
theorem middleCount_le_middleCount_add_band (m A B : ℕ) :
    middleCount m A ≤ middleCount m B + 2 * bandCount m A B := by
  have hpoint (d : ℕ) :
      (if A < d ∧ A < m / d then (1 : ℕ) else 0) ≤
        (if B < d ∧ B < m / d then 1 else 0) +
          (if A < d ∧ d ≤ B then 1 else 0) +
            (if A < m / d ∧ m / d ≤ B then 1 else 0) := by
    split_ifs <;> omega
  have hs := Finset.sum_le_sum (fun d (_ : d ∈ m.divisors) => hpoint d)
  simp only [Finset.sum_add_distrib] at hs
  have hswap :
      (∑ d ∈ m.divisors, if A < m / d ∧ m / d ≤ B then (1 : ℕ) else 0) =
        ∑ d ∈ m.divisors, if A < d ∧ d ≤ B then (1 : ℕ) else 0 :=
    Nat.sum_div_divisors m (fun d => if A < d ∧ d ≤ B then (1 : ℕ) else 0)
  rw [hswap] at hs
  simpa only [middleCount, bandCount, Finset.card_filter, two_mul, ← add_assoc] using hs

/-- The same band can be counted inside the fixed interval `1, ..., B`. -/
theorem bandCount_eq (m A B : ℕ) :
    bandCount m A B = ((Icc 1 B).filter fun d => A < d ∧ d ∈ m.divisors).card := by
  unfold bandCount
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, hAd, hdB⟩
    exact ⟨⟨Nat.pos_of_mem_divisors hd, hdB⟩, hAd, hd⟩
  · rintro ⟨⟨_, hdB⟩, hAd, hd⟩
    exact ⟨hd, hAd, hdB⟩

/-- Root count in the complete set of representatives below a modulus.
For polynomial value sequences this is their usual congruence root count. -/
def prefixRootCount (a : ℕ → ℕ) (q : ℕ) : ℕ :=
  ((range q).filter fun n => q ∣ a n).card

/-- Switching the two finite summations removes the moving band. -/
theorem sum_bandCount_le_rootCount (a : ℕ → ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, bandCount (a n) n N) ≤
      ∑ q ∈ Icc 1 N, prefixRootCount a q := by
  simp_rw [bandCount_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q _
  rw [← Finset.card_filter]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hn.2.1, Nat.dvd_of_mem_divisors hn.2.2⟩

/-- A partial sum of one fixed sequence, instead of a moving divisor cutoff. -/
noncomputable def fixedMiddleSum (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (middleCount (a n) n : ℝ)

noncomputable def rootSum (a : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, (prefixRootCount a q : ℝ)

/-- The moving and fixed cutoff sums differ by at most twice the cumulative root count.
No asymptotic hypothesis, irreducibility, or positivity is used here. -/
theorem fixedMiddleSum_bounds (a : ℕ → ℕ) (N : ℕ) :
    0 ≤ fixedMiddleSum a N - middleSum a N ∧
      fixedMiddleSum a N - middleSum a N ≤ 2 * rootSum a N := by
  constructor
  · apply sub_nonneg.mpr
    apply Finset.sum_le_sum
    intro n hn
    exact_mod_cast middleCount_antitone (a n) (Finset.mem_Icc.mp hn).2
  · have hpoint : (∑ n ∈ Icc 1 N, middleCount (a n) n) ≤
        (∑ n ∈ Icc 1 N, middleCount (a n) N) +
          2 * ∑ n ∈ Icc 1 N, bandCount (a n) n N := by
      simpa only [Finset.sum_add_distrib, Finset.mul_sum] using
        (Finset.sum_le_sum fun n (_ : n ∈ Icc 1 N) =>
          middleCount_le_middleCount_add_band (a n) n N)
    have h := hpoint.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (sum_bandCount_le_rootCount a N)) _)
    have hreal : fixedMiddleSum a N ≤ middleSum a N + 2 * rootSum a N := by
      unfold fixedMiddleSum middleSum rootSum
      exact_mod_cast h
    linarith

/-- The fixed-cutoff replacement is nondecreasing in the input endpoint. -/
theorem fixedMiddleSum_monotone (a : ℕ → ℕ) : Monotone (fixedMiddleSum a) := by
  intro M N hMN
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_Icc] at *
    exact ⟨hn.1, hn.2.trans hMN⟩
  · intros
    positivity

/-- An `O(N)` root mean makes the cutoff replacement negligible after normalization. -/
theorem fixedMiddleSum_sub_tendsto_zero (a : ℕ → ℕ) (K : ℝ)
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum a N ≤ K * N) :
    Tendsto (fun N : ℕ =>
      (fixedMiddleSum a N - middleSum a N) / ((N : ℝ) * Real.log N))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => (2 * K) / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' _ _ hup
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    apply div_nonneg (fixedMiddleSum_bounds a N).1
    apply mul_nonneg (Nat.cast_nonneg N)
    apply Real.log_nonneg
    norm_cast
    omega
  · filter_upwards [hroot, eventually_ge_atTop (2 : ℕ)] with N hr hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    calc
      (fixedMiddleSum a N - middleSum a N) / ((N : ℝ) * Real.log N) ≤
          (2 * (K * N)) / ((N : ℝ) * Real.log N) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hNpos hlogpos))
        linarith [(fixedMiddleSum_bounds a N).2]
      _ = (2 * K) / Real.log N := by
        field_simp

/-- The two balanced-divisor sums have exactly the same finite limits. -/
theorem middle_limit_iff_fixed (a : ℕ → ℕ) (K L : ℝ)
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum a N ≤ K * N) :
    Tendsto (fun N : ℕ => middleSum a N / ((N : ℝ) * Real.log N))
        atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => fixedMiddleSum a N / ((N : ℝ) * Real.log N))
        atTop (𝓝 L) := by
  have hdiff := fixedMiddleSum_sub_tendsto_zero a K hroot
  constructor
  · intro h
    have hs := h.add hdiff
    simp only [add_zero] at hs
    convert hs using 1
    ext N
    ring
  · intro h
    have hs := h.sub hdiff
    simp only [sub_zero] at hs
    convert hs using 1
    ext N
    ring

/-- Under the stated root and small-divisor estimates, the remaining assertion is
exactly convergence of the normalized partial sum of the fixed balanced-divisor sequence. -/
theorem exists_positive_limit_iff_fixed (a : ℕ → ℕ) (K κ : ℝ) (hκ : 0 < κ)
    (hroot : ∀ᶠ N : ℕ in atTop, rootSum a N ≤ K * N)
    (hsmall : Tendsto (fun N : ℕ => smallSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 κ))
    (hoverlap : Tendsto (fun N : ℕ => overlapSum a N / ((N : ℝ) * Real.log N))
      atTop (𝓝 0)) :
    (∃ c > (0 : ℝ),
      Tendsto (fun N : ℕ => tauSum a N / ((N : ℝ) * Real.log N)) atTop (𝓝 c)) ↔
      ∃ L : ℝ, Tendsto (fun N : ℕ => fixedMiddleSum a N / ((N : ℝ) * Real.log N))
        atTop (𝓝 L) := by
  rw [exists_positive_limit_iff_middle a κ hκ hsmall hoverlap]
  exact exists_congr fun L => middle_limit_iff_fixed a K L hroot

end Erdos975.DivisorReduction
