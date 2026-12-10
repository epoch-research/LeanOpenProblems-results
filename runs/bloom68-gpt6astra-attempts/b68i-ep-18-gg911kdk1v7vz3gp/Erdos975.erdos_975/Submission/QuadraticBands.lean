import Submission.SmallDivisors
import Submission.RealVariable

/-!
# Periodic predicates in a fixed multiplicative band

The band is written using natural inequalities `n ≤ L*d` and `d ≤ U*n`.
After swapping the indices, the inputs for a fixed positive modulus lie in
`[0,L*d]`, which is contained in `L+1` complete periods. Thus the whole band
costs at most `(L+1) * R(U*N)`. No eventual hypothesis is used in this count.
-/

open Filter
open scoped Topology

namespace Erdos975

noncomputable section

variable (P : ℕ → ℕ → Prop) [∀ d, DecidablePred (P d)]

/-- Successful positive moduli in a fixed multiplicative band about `n`. -/
def quadraticBandCount (L U n : ℕ) : ℕ :=
  ((Finset.Icc 1 (U * n)).filter (fun d ↦ n ≤ L * d ∧ P d n)).card

/-- The inclusive partial sum of the multiplicative-band counts. -/
def quadraticBandSum (L U N : ℕ) : ℝ :=
  ∑ n ≤ N, (quadraticBandCount P L U n : ℝ)

lemma quadraticBandSum_nonneg (L U N : ℕ) :
    0 ≤ quadraticBandSum P L U N :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- A generic band-counting estimate. The constants and the endpoint may be
zero; only the moduli being counted have to be positive. -/
theorem quadraticBandSum_le_residueSum
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n) (L U N : ℕ) :
    quadraticBandSum P L U N ≤ ((L : ℝ) + 1) * residueSum P (U * N) := by
  unfold quadraticBandSum
  calc
    (∑ n ≤ N, (quadraticBandCount P L U n : ℝ)) ≤
        ∑ n ≤ N, ∑ d ∈ Finset.Icc 1 (U * N),
          if n ≤ L * d ∧ P d n then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      unfold quadraticBandCount
      rw [Finset.natCast_card_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_Icc.mpr ⟨hd1,
          hdn.trans (Nat.mul_le_mul_left U (Finset.mem_Iic.mp hn))⟩
      · intro d _ _
        split_ifs <;> norm_num
    _ = ∑ d ∈ Finset.Icc 1 (U * N), ∑ n ≤ N,
          if n ≤ L * d ∧ P d n then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 (U * N),
          ((L : ℝ) + 1) * (residueCount P d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd0 : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
      rw [Finset.sum_boole]
      have hcard :
          ((Finset.Iic N).filter (fun n ↦ n ≤ L * d ∧ P d n)).card ≤
            (L + 1) * residueCount P d := by
        unfold residueCount
        rw [← periodic_card_Ico_blocks (P d) (fun n ↦ propext (hP d hd0 n)) 0 (L + 1)]
        apply Finset.card_le_card
        intro n hn
        obtain ⟨_, hnd, hpn⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le n, ?_⟩, hpn⟩
        simp only [zero_add]
        nlinarith
      exact_mod_cast hcard
    _ = ((L : ℝ) + 1) * residueSum P (U * N) := by
      rw [residueSum, Finset.mul_sum]

/-- Under a global linear residue bound, the band has a global linear bound. -/
theorem quadraticBandSum_le_linear
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n)
    (C : ℝ) (hR : ∀ N : ℕ, residueSum P N ≤ C * (N : ℝ))
    (L U N : ℕ) :
    quadraticBandSum P L U N ≤ (((L : ℝ) + 1) * C * (U : ℝ)) * (N : ℝ) := by
  calc
    quadraticBandSum P L U N ≤ ((L : ℝ) + 1) * residueSum P (U * N) :=
      quadraticBandSum_le_residueSum P hP L U N
    _ ≤ ((L : ℝ) + 1) * (C * ((U * N : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hR (U * N)) (by positivity)
    _ = _ := by push_cast; ring

/-- A fixed band is negligible on the `N log N` scale. -/
theorem quadraticBandSum_normalized_tendsto_zero
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n)
    (hR : ∃ C : ℝ, ∀ N : ℕ, residueSum P N ≤ C * (N : ℝ))
    (L U : ℕ) :
    Tendsto
      (fun N : ℕ ↦ quadraticBandSum P L U N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hR
  let K : ℝ := ((L : ℝ) + 1) * C * (U : ℝ)
  have hlim : Tendsto (fun N : ℕ ↦ K / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact div_nonneg (quadraticBandSum_nonneg P L U N)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1))
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    calc
      quadraticBandSum P L U N / ((N : ℝ) * Real.log (N : ℝ)) ≤
          (K * (N : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right (quadraticBandSum_le_linear P hP C hC L U N)
          (mul_nonneg hN0.le (Real.log_nonneg hN1))
      _ = K / Real.log (N : ℝ) := by
        rw [mul_comm K (N : ℝ), mul_div_mul_left _ _ hN0.ne']

/-- Eventual domination by a band suffices: truncate the exceptional prefix,
apply the global band count only to the truncated summands, and then restore
the prefix by the finite-change lemma. In particular, no bound is required
for every `n ≤ N` simultaneously. -/
theorem quadratic_band_dominated_sum_tendsto_zero
    (hP : ∀ d > 0, ∀ n, P d (n + d) ↔ P d n)
    (hR : ∃ C : ℝ, ∀ N : ℕ, residueSum P N ≤ C * (N : ℝ))
    (L U : ℕ) (a : ℕ → ℝ)
    (ha : ∀ᶠ n : ℕ in atTop, |a n| ≤ (quadraticBandCount P L U n : ℝ)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, a n) / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ha
  let b : ℕ → ℝ := fun n ↦ if n₀ ≤ n then a n else 0
  have heq : a =ᶠ[atTop] b := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp only [b, if_pos hn]
  have hb : ∀ n, |b n| ≤ (quadraticBandCount P L U n : ℝ) := by
    intro n
    dsimp only [b]
    split_ifs with hn
    · exact hn₀ n hn
    · simpa only [abs_zero] using Nat.cast_nonneg (α := ℝ) (quadraticBandCount P L U n)
  have hsum (N : ℕ) : |∑ n ≤ N, b n| ≤ quadraticBandSum P L U N := by
    calc
      |∑ n ≤ N, b n| ≤ ∑ n ≤ N, |b n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ quadraticBandSum P L U N := Finset.sum_le_sum fun n _ ↦ hb n
  apply (tendsto_normalized_sum_iff_of_eventuallyEq a b heq 0).mpr
  apply squeeze_zero_norm'
    (a := fun N : ℕ ↦ quadraticBandSum P L U N / ((N : ℝ) * Real.log (N : ℝ)))
    ?_ (quadraticBandSum_normalized_tendsto_zero P hP hR L U)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hden : 0 < (N : ℝ) * Real.log (N : ℝ) :=
    mul_pos (lt_trans zero_lt_one hN1) (Real.log_pos hN1)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (hsum N) hden.le

end

end Erdos975
