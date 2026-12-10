import FormalConjecturesUtil

/-!
# Small divisors for periodic predicates

Let `P d n` be a predicate that, for positive `d`, is periodic in `n` with
period `d`.  `residueCount P d` counts the successful residues in `[0,d)`,
`residueHarmonicSum P N` is the sum of `residueCount P d / d` for `1 ≤ d ≤ N`,
and `residueSum P N` is the corresponding unweighted sum.

The intrinsic `smallDivisorSum P N` counts pairs `1 ≤ d ≤ n ≤ N` satisfying
`P d n`.  We interchange the two indices and count complete periods, obtaining
`N * H(N) - 2 * R(N) ≤ T(N) ≤ N * H(N)`.

All the counting results apply to an arbitrary decidable predicate.  In
particular, one can later take `P d n := (d : ℤ) ∣ f.eval (n : ℤ)` after proving
its elementary algebraic periodicity.  No polynomial or conjectural result
is assumed here.
-/

open Filter
open scoped Topology

namespace Erdos975

noncomputable section

section Definitions

variable (P : ℕ → ℕ → Prop) [∀ d, DecidablePred (P d)]

/-- The number of successful residues modulo `d`. -/
def residueCount (d : ℕ) : ℕ :=
  ((Finset.range d).filter (P d)).card

/-- The unweighted residue sum `R(N)`. The modulus zero is excluded. -/
def residueSum (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, (residueCount P d : ℝ)

/-- The harmonic residue sum `H(N)`. The modulus zero is excluded. -/
def residueHarmonicSum (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, (residueCount P d : ℝ) / (d : ℝ)

/-- The intrinsic number of successful small divisors of `n`. -/
def smallDivisorCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => P d n)).card

/-- The intrinsic summatory small-divisor count `T(N)`, including the zero
summand at `n = 0`. -/
def smallDivisorSum (N : ℕ) : ℝ :=
  ∑ n ≤ N, (smallDivisorCount P n : ℝ)

/-- The contribution of a fixed modulus `d` after interchanging the indices. -/
def smallModulusCount (d N : ℕ) : ℕ :=
  ((Finset.Icc d N).filter (P d)).card

lemma residueSum_nonneg (N : ℕ) : 0 ≤ residueSum P N := by
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma residueHarmonicSum_nonneg (N : ℕ) : 0 ≤ residueHarmonicSum P N := by
  exact Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma smallDivisorSum_nonneg (N : ℕ) : 0 ≤ smallDivisorSum P N := by
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Swapping `n` and `d` in the triangular region `1 ≤ d ≤ n ≤ N`. -/
theorem smallDivisorSum_eq_sum_moduli (N : ℕ) :
    smallDivisorSum P N =
      ∑ d ∈ Finset.Icc 1 N, (smallModulusCount P d N : ℝ) := by
  unfold smallDivisorSum smallDivisorCount smallModulusCount
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
  simp only [Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
    Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_add]
  simp_rw [← Finset.sum_boole, ← Finset.Ico_add_one_right_eq_Icc]
  exact (Finset.sum_Ico_Ico_comm 1 (N + 1)
    (fun d n => if P d n then (1 : ℝ) else 0)).symm

end Definitions

section PeriodicCounting

/-- Counting a periodic predicate on an initial segment consisting of complete
periods. -/
lemma periodic_nat_count_mul (p : ℕ → Prop) [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (k : ℕ) :
    Nat.count p (k * d) = k * Nat.count p d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift : (fun n => p (n + d)) = p := funext hp
    rw [Nat.succ_mul, Nat.count_add']
    simp only [hshift, ih, Nat.succ_mul]

/-- Every interval of `k` complete periods has exactly `k` times the residue
count, independently of its starting point. -/
lemma periodic_card_Ico_blocks (p : ℕ → Prop) [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (a k : ℕ) :
    ((Finset.Ico a (a + k * d)).filter p).card =
      k * ((Finset.range d).filter p).card := by
  rw [Nat.filter_Ico_card_eq_of_periodic a (k * d) p (hp.nat_mul k),
    periodic_nat_count_mul p hp, Nat.count_eq_card_filter_range]

/-- If `K = N / d`, then `[d,N]` contains at least `K-1` and at most `K`
complete-period counts. In particular, this estimate retains the residue
count, rather than replacing the error by the possibly much larger `d`. -/
lemma periodic_card_Icc_bounds (p : ℕ → Prop) [DecidablePred p] {d N : ℕ}
    (hd : 0 < d) (hdN : d ≤ N) (hp : Function.Periodic p d) :
    (N / d - 1) * ((Finset.range d).filter p).card ≤
        ((Finset.Icc d N).filter p).card ∧
      ((Finset.Icc d N).filter p).card ≤
        (N / d) * ((Finset.range d).filter p).card := by
  have hk : 1 ≤ N / d := Nat.div_pos hdN hd
  have hlo : d + (N / d - 1) * d ≤ N := by
    calc
      d + (N / d - 1) * d = (N / d - 1 + 1) * d := by ring
      _ = (N / d) * d := by rw [Nat.sub_add_cancel hk]
      _ ≤ N := Nat.div_mul_le_self N d
  have hhi : N < d + (N / d) * d := by
    simpa [Nat.mul_add, Nat.mul_comm, Nat.add_comm] using Nat.lt_mul_div_succ N hd
  constructor
  · rw [← periodic_card_Ico_blocks p hp d (N / d - 1)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro n hn
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    omega
  · rw [← periodic_card_Ico_blocks p hp d (N / d)]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro n hn
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
    omega

end PeriodicCounting

section SmallDivisorEstimate

variable (P : ℕ → ℕ → Prop) [∀ d, DecidablePred (P d)]
variable (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n)

include hP

/-- The complete-period bounds for one positive modulus in the intrinsic sum. -/
lemma smallModulusCount_bounds {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (N / d - 1) * residueCount P d ≤ smallModulusCount P d N ∧
      smallModulusCount P d N ≤ (N / d) * residueCount P d := by
  exact periodic_card_Icc_bounds (P d) hd hdN (fun n => propext (hP d hd n))

/-- Replacing the integer quotient by the real quotient costs at most two
residue counts for each modulus. -/
lemma smallModulusCount_real_bounds {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (N : ℝ) * ((residueCount P d : ℝ) / (d : ℝ)) - 2 * (residueCount P d : ℝ) ≤
        (smallModulusCount P d N : ℝ) ∧
      (smallModulusCount P d N : ℝ) ≤
        (N : ℝ) * ((residueCount P d : ℝ) / (d : ℝ)) := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) ≤ (residueCount P d : ℝ) := Nat.cast_nonneg _
  have hk : 1 ≤ N / d := Nat.div_pos hdN hd
  obtain ⟨hl, hu⟩ := smallModulusCount_bounds P hP hd hdN
  have hl' : (((N / d : ℕ) : ℝ) - 1) * (residueCount P d : ℝ) ≤
      (smallModulusCount P d N : ℝ) := by
    have hc : (((N / d - 1) * residueCount P d : ℕ) : ℝ) ≤
        (smallModulusCount P d N : ℝ) := by exact_mod_cast hl
    simpa only [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] using hc
  have hu' : (smallModulusCount P d N : ℝ) ≤
      ((N / d : ℕ) : ℝ) * (residueCount P d : ℝ) := by exact_mod_cast hu
  have hfloorlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self N d
  have hfloorhi : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hd').mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N hd).le
  have heq : (N : ℝ) * ((residueCount P d : ℝ) / (d : ℝ)) =
      (N : ℝ) / (d : ℝ) * (residueCount P d : ℝ) := by ring
  rw [heq]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hfloorhi hr]
  · nlinarith [mul_le_mul_of_nonneg_right hfloorlo hr]

/-- The intrinsic count is squeezed between `N * H(N) - 2 * R(N)` and
`N * H(N)`, uniformly for every natural `N`, including zero. -/
theorem smallDivisorSum_bounds (N : ℕ) :
    (N : ℝ) * residueHarmonicSum P N - 2 * residueSum P N ≤ smallDivisorSum P N ∧
      smallDivisorSum P N ≤ (N : ℝ) * residueHarmonicSum P N := by
  rw [smallDivisorSum_eq_sum_moduli]
  constructor
  · calc
      (N : ℝ) * residueHarmonicSum P N - 2 * residueSum P N =
          ∑ d ∈ Finset.Icc 1 N,
            ((N : ℝ) * ((residueCount P d : ℝ) / (d : ℝ)) -
              2 * (residueCount P d : ℝ)) := by
        simp only [residueHarmonicSum, residueSum, Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (smallModulusCount P d N : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd
        exact (smallModulusCount_real_bounds P hP (by omega) hdN).1
  · calc
      (∑ d ∈ Finset.Icc 1 N, (smallModulusCount P d N : ℝ)) ≤
          ∑ d ∈ Finset.Icc 1 N, (N : ℝ) * ((residueCount P d : ℝ) / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd
        exact (smallModulusCount_real_bounds P hP (by omega) hdN).2
      _ = (N : ℝ) * residueHarmonicSum P N := by
        rw [residueHarmonicSum, Finset.mul_sum]

/-- A uniform small-divisor error estimate with the explicit constant `2`. -/
theorem smallDivisorSum_error_le (N : ℕ) :
    |smallDivisorSum P N - (N : ℝ) * residueHarmonicSum P N| ≤ 2 * residueSum P N := by
  obtain ⟨hl, hu⟩ := smallDivisorSum_bounds P hP N
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

end SmallDivisorEstimate

section ConditionalLimit

variable (P : ℕ → ℕ → Prop) [∀ d, DecidablePred (P d)]

/-- A linear bound for the nonnegative residue sum makes its contribution
negligible on the `N log N` scale. Periodicity is not needed for this step. -/
lemma residueSum_div_mul_log_tendsto_zero_of_linear_bound
    (hR : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, residueSum P N ≤ C * (N : ℝ)) :
    Tendsto (fun N : ℕ => residueSum P N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hR
  have hlim : Tendsto (fun N : ℕ => C / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hlog : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    exact div_nonneg (residueSum_nonneg P N)
      (mul_nonneg (Nat.cast_nonneg _) hlog)
  · filter_upwards [hC, eventually_ge_atTop (2 : ℕ)] with N hCN hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    calc
      residueSum P N / ((N : ℝ) * Real.log (N : ℝ)) ≤
          (C * (N : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right hCN (mul_nonneg hN0.le hlog)
      _ = C / Real.log (N : ℝ) := by
        rw [mul_comm C (N : ℝ), mul_div_mul_left _ _ hN0.ne']

/-- The proven counting error tends to zero after normalization, whenever
the normalized residue sum does. -/
theorem smallDivisorSum_normalized_error_tendsto_zero
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n)
    (hR : Tendsto (fun N : ℕ => residueSum P N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ =>
      (smallDivisorSum P N - (N : ℝ) * residueHarmonicSum P N) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ =>
      2 * residueSum P N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hR.const_mul 2
  apply squeeze_zero_norm' (a := fun N : ℕ =>
    2 * residueSum P N / ((N : ℝ) * Real.log (N : ℝ))) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hden : 0 < (N : ℝ) * Real.log (N : ℝ) :=
    mul_pos (lt_trans zero_lt_one hN1) (Real.log_pos hN1)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (smallDivisorSum_error_le P hP N) hden.le

/-- Conditional small-divisor asymptotic: the limit of `H(N) / log N`
transfers to the intrinsic `T(N) / (N log N)` if `R(N) / (N log N) → 0`. -/
theorem smallDivisorSum_tendsto
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n) {A : ℝ}
    (hH : Tendsto (fun N : ℕ => residueHarmonicSum P N / Real.log (N : ℝ))
      atTop (𝓝 A))
    (hR : Tendsto (fun N : ℕ => residueSum P N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => smallDivisorSum P N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 A) := by
  have hlim := hH.add (smallDivisorSum_normalized_error_tendsto_zero P hP hR)
  simp only [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [← mul_div_mul_left (residueHarmonicSum P N) (Real.log (N : ℝ)) hN0]
  ring

/-- The conditional small-divisor limit under the usual linear bound on the
unweighted residue sum. No positivity assumption on the limiting constant
is needed. -/
theorem smallDivisorSum_tendsto_of_residueSum_linear
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n) {A : ℝ}
    (hH : Tendsto (fun N : ℕ => residueHarmonicSum P N / Real.log (N : ℝ))
      atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, residueSum P N ≤ C * (N : ℝ)) :
    Tendsto (fun N : ℕ => smallDivisorSum P N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 A) := by
  exact smallDivisorSum_tendsto P hP hH
    (residueSum_div_mul_log_tendsto_zero_of_linear_bound P hR)

end ConditionalLimit

end

end Erdos975
