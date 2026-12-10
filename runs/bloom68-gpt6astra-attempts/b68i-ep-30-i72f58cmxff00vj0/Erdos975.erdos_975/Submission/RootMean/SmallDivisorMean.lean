import Submission.RootMean.RootMean
import Submission.MiddleReduction

/-!
# The small-divisor mean

Periodic congruence counting transfers the root-count means to the actual
`MiddleReduction975.smallSum`, including its natural-floor and zero conventions.
Only eventual positivity is needed to compare the algebraic divisor count with
that definition. No result from `Submission.Spec` is imported.
-/

set_option autoImplicit false

open Polynomial Filter Finset Asymptotics
open scoped Topology

namespace RootMean975

/-- Divisibility of polynomial values is periodic with the modulus. -/
lemma dvd_eval_periodic (f : ℤ[X]) (d : ℕ) :
    Function.Periodic (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ)) d := by
  intro n
  apply propext
  change (d : ℤ) ∣ f.eval ((n + d : ℕ) : ℤ) ↔ (d : ℤ) ∣ f.eval (n : ℤ)
  rw [← eval₂_intCast_eq_zero_iff_dvd, ← eval₂_intCast_eq_zero_iff_dvd]
  simp

/-- One complete period contains exactly `rho f d` roots. -/
lemma count_roots_period (f : ℤ[X]) (d : ℕ) (hd : 0 < d) :
    Nat.count (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ)) d = rho f d := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let e : {n // n ∈ (range d).filter (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ))} ≃
      RootsMod f d :=
    { toFun := fun n => ⟨(n.1 : ZMod d), by
        have h := (eval₂_intCast_eq_zero_iff_dvd f d (n.1 : ℤ)).mpr
          (mem_filter.mp n.2).2
        simpa only [Int.cast_natCast] using h⟩
      invFun := fun r => ⟨r.1.val, mem_filter.mpr ⟨mem_range.mpr r.1.val_lt, by
        apply (eval₂_intCast_eq_zero_iff_dvd f d (r.1.val : ℤ)).mp
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using r.2⟩⟩
      left_inv := fun n => Subtype.ext
        (ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp n.2).1))
      right_inv := fun r => Subtype.ext (ZMod.natCast_zmod_val r.1) }
  calc
    Nat.count (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ)) d =
        Nat.card {n // n ∈ (range d).filter (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ))} := by
      simp only [Nat.count_eq_card_filter_range, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = rho f d := Nat.card_congr e

/-- The count in a whole number of periods, for an arbitrary periodic predicate. -/
lemma periodic_count_mul {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (k : ℕ) :
    Nat.count p (k * d) = k * Nat.count p d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have he : (fun n : ℕ => p (n + d)) = p := funext hp
    simp only [he, ih, Nat.succ_mul]

/-- The remainder of a periodic count costs at most one period's root count. -/
lemma periodic_count_bounds {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (hd : 0 < d) (M : ℕ) :
    (M : ℝ) / d * Nat.count p d - Nat.count p d ≤ (Nat.count p M : ℝ) ∧
      (Nat.count p M : ℝ) ≤ (M : ℝ) / d * Nat.count p d + Nat.count p d := by
  have hlo : (M / d) * Nat.count p d ≤ Nat.count p M := by
    rw [← periodic_count_mul hp]
    exact Nat.count_monotone p (Nat.div_mul_le_self M d)
  have hup : Nat.count p M ≤ (M / d + 1) * Nat.count p d := by
    rw [← periodic_count_mul hp]
    apply Nat.count_monotone p
    simpa only [mul_comm] using (Nat.lt_mul_div_succ M hd).le
  have hloR : (↑(M / d) : ℝ) * Nat.count p d ≤ (Nat.count p M : ℝ) := by
    exact_mod_cast hlo
  have hupR : (Nat.count p M : ℝ) ≤ ((↑(M / d) : ℝ) + 1) * Nat.count p d := by
    exact_mod_cast hup
  have hfloor := Nat.lt_floor_add_one ((M : ℝ) / d)
  rw [Nat.floor_div_eq_div] at hfloor
  have hdiv : (↑(M / d) : ℝ) ≤ (M : ℝ) / d := Nat.cast_div_le
  have hc : 0 ≤ (Nat.count p d : ℝ) := Nat.cast_nonneg _
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hfloor.le hc]
  · nlinarith [mul_le_mul_of_nonneg_right hdiv hc]

/-- The row after reversing the small-divisor summation. -/
def rootIntervalCount (f : ℤ[X]) (d N : ℕ) : ℕ :=
  ((Icc d N).filter (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ))).card

/-- Removing the first complete period gives the exact truncated row count. -/
lemma rootIntervalCount_add_period (f : ℤ[X]) (d N : ℕ) (hd : 0 < d)
    (hdN : d ≤ N + 1) :
    rootIntervalCount f d N + rho f d =
      Nat.count (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ)) (N + 1) := by
  have hi : Ico d (N + 1) = Icc d N := by
    ext n
    simp only [mem_Ico, mem_Icc]
    omega
  have h := sum_range_add_sum_Ico
    (fun n : ℕ => if (d : ℤ) ∣ f.eval (n : ℤ) then (1 : ℕ) else 0) hdN
  simp only [sum_boole, Nat.cast_id, hi, ← Nat.count_eq_card_filter_range,
    count_roots_period f d hd] at h
  simpa only [rootIntervalCount, add_comm] using h

/-- Uniform discrepancy for a row; the constant is independent of the polynomial. -/
lemma rootIntervalCount_error (f : ℤ[X]) (d N : ℕ) (hd : 0 < d)
    (hdN : d ≤ N) :
    |(rootIntervalCount f d N : ℝ) - (N : ℝ) * ((rho f d : ℝ) / d)| ≤
      2 * (rho f d : ℝ) := by
  have hb := periodic_count_bounds (dvd_eval_periodic f d) hd (N + 1)
  rw [count_roots_period f d hd] at hb
  have he : (rootIntervalCount f d N : ℝ) + (rho f d : ℝ) =
      (Nat.count (fun n : ℕ => (d : ℤ) ∣ f.eval (n : ℤ)) (N + 1) : ℝ) := by
    exact_mod_cast rootIntervalCount_add_period f d N hd (by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hi : 0 ≤ 1 / (d : ℝ) := by positivity
  have hi1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hdR).mpr (by exact_mod_cast hd)
  have hr : 0 ≤ (rho f d : ℝ) := Nat.cast_nonneg _
  have hstep : (↑(N + 1) : ℝ) / d * (rho f d : ℝ) =
      (N : ℝ) * ((rho f d : ℝ) / d) + (1 / (d : ℝ)) * (rho f d : ℝ) := by
    push_cast
    ring
  rw [hstep] at hb
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hi hr]
  · nlinarith [mul_le_mul_of_nonneg_right hi1 hr]

/-- The algebraic count, valid even when a polynomial value is zero or negative. -/
noncomputable def algebraicSmallSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, (((Icc 1 n).filter (fun d : ℕ => (d : ℤ) ∣ f.eval (n : ℤ))).card : ℝ)

/-- Reversal of the triangular small-divisor sum. -/
lemma algebraicSmallSum_swap (f : ℤ[X]) (N : ℕ) :
    algebraicSmallSum f N = ∑ d ∈ Icc 1 N, (rootIntervalCount f d N : ℝ) := by
  classical
  have hI (a b : ℕ) : Ico a (b + 1) = Icc a b := by
    ext n
    simp only [mem_Ico, mem_Icc]
    omega
  have hzero : algebraicSmallSum f N =
      ∑ n ∈ Icc 1 N,
        (((Icc 1 n).filter (fun d : ℕ => (d : ℤ) ∣ f.eval (n : ℤ))).card : ℝ) := by
    symm
    apply sum_subset
    · intro n hn
      exact mem_Iic.mpr (mem_Icc.mp hn).2
    · intro n hn hn'
      have hn0 : n = 0 := by
        simp only [mem_Iic] at hn
        simp only [mem_Icc, not_and, not_le] at hn'
        omega
      subst n
      simp
  rw [hzero]
  have h := sum_Ico_Ico_comm 1 (N + 1)
    (fun d n : ℕ => if (d : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0)
  simp only [hI, sum_boole] at h
  exact h.symm

/-- The total error is bounded by twice the unweighted root sum. -/
theorem algebraicSmallSum_error (f : ℤ[X]) (N : ℕ) :
    |algebraicSmallSum f N -
      (N : ℝ) * (∑ d ∈ Icc 1 N, (rho f d : ℝ) / (d : ℝ))| ≤
        2 * ∑ d ∈ Icc 1 N, (rho f d : ℝ) := by
  rw [algebraicSmallSum_swap, mul_sum, ← sum_sub_distrib]
  calc
    |∑ d ∈ Icc 1 N, ((rootIntervalCount f d N : ℝ) -
        (N : ℝ) * ((rho f d : ℝ) / (d : ℝ)))| ≤
        ∑ d ∈ Icc 1 N, |(rootIntervalCount f d N : ℝ) -
          (N : ℝ) * ((rho f d : ℝ) / (d : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, 2 * (rho f d : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact rootIntervalCount_error f d N (by have := (mem_Icc.mp hd).1; omega)
        (mem_Icc.mp hd).2
    _ = _ := (mul_sum _ _ _).symm

/-- A linear bound for the root counts makes the normalized counting error vanish. -/
theorem algebraicSmallSum_normalized_error (f : ℤ[X])
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x)) :
    Tendsto (fun x : ℝ => (algebraicSmallSum f ⌊x⌋₊ -
      (⌊x⌋₊ : ℝ) * (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ))) /
        (x * Real.log x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hO.bound
  have ht : Tendsto (fun x : ℝ => (2 * C) / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero_norm' ?_ ht
  filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with x hxC hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hs0 : 0 ≤ ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs : (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) ≤ C * x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hs0, abs_of_pos hx0] using hxC
  calc
    ‖(algebraicSmallSum f ⌊x⌋₊ - (⌊x⌋₊ : ℝ) *
        (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ))) / (x * Real.log x)‖ =
        |algebraicSmallSum f ⌊x⌋₊ - (⌊x⌋₊ : ℝ) *
          (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ))| / (x * Real.log x) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx0 hl)]
    _ ≤ (2 * (C * x)) / (x * Real.log x) :=
      div_le_div_of_nonneg_right ((algebraicSmallSum_error f ⌊x⌋₊).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))) (mul_pos hx0 hl).le
    _ = (2 * C) / Real.log x := by
      field_simp

/-- The logarithmic root mean is the algebraic small-divisor mean, at real cutoffs. -/
theorem tendsto_algebraicSmallSum (f : ℤ[X]) {κ : ℝ}
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x))
    (hlog : Tendsto (fun x : ℝ =>
      (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ)) / Real.log x)
        atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => algebraicSmallSum f ⌊x⌋₊ / (x * Real.log x))
      atTop (𝓝 κ) := by
  have hmain : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) / x) *
      ((∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ)) / Real.log x))
        atTop (𝓝 κ) := by
    simpa only [one_mul] using tendsto_nat_floor_div_atTop.mul hlog
  have ht := hmain.add (algebraicSmallSum_normalized_error f hO)
  simp only [add_zero] at ht
  apply ht.congr
  intro x
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- For a positive value, the actual natural divisors are exactly the algebraic ones. -/
lemma smallDivisors_eq_algebraic (f : ℤ[X]) (n : ℕ) (hpos : 1 ≤ f.eval (n : ℤ)) :
    DivisorPartition975.smallDivisors ⌊f.eval (n : ℤ)⌋₊ n =
      (Icc 1 n).filter (fun d : ℕ => (d : ℤ) ∣ f.eval (n : ℤ)) := by
  have heval : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
    rw [Nat.floor_int]
    exact Int.toNat_of_nonneg (by omega)
  have hne : ⌊f.eval (n : ℤ)⌋₊ ≠ 0 := by
    intro hz
    have h := congrArg (fun m : ℕ => (m : ℤ)) hz
    rw [heval] at h
    simp only [Nat.cast_zero] at h
    omega
  ext d
  unfold DivisorPartition975.smallDivisors
  constructor
  · intro hd
    have hdiv := (mem_filter.mp hd).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv,
      (mem_filter.mp hd).2⟩, ?_⟩
    rw [← heval, Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mem_divisors hdiv
  · intro hd
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hne⟩,
      (mem_Icc.mp (mem_filter.mp hd).1).2⟩
    rw [← Int.natCast_dvd_natCast, heval]
    exact (mem_filter.mp hd).2

/-- Eventual positivity leaves only a fixed initial-segment correction. -/
theorem smallSum_sub_algebraicSmallSum_eventually_constant (f : ℤ[X])
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      MiddleReduction975.smallSum f x - algebraicSmallSum f ⌊x⌋₊ = C := by
  have hp : ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ) :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hpos
  have he : (fun n : ℕ =>
      ((DivisorPartition975.smallDivisors ⌊f.eval (n : ℤ)⌋₊ n).card : ℝ)) =ᶠ[atTop]
      (fun n : ℕ =>
        (((Icc 1 n).filter (fun d : ℕ => (d : ℤ) ∣ f.eval (n : ℤ))).card : ℝ)) := by
    filter_upwards [hp] with n hn
    rw [smallDivisors_eq_algebraic f n hn]
  exact MiddleReduction975.partial_sum_difference_constant _ _ he

/-- The difference between the actual and algebraic counts is negligible. -/
theorem smallSum_algebraic_normalized_error (f : ℤ[X])
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun x : ℝ =>
      (MiddleReduction975.smallSum f x - algebraicSmallSum f ⌊x⌋₊) /
        (x * Real.log x)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := smallSum_sub_algebraicSmallSum_eventually_constant f hpos
  apply (MiddleReduction975.constant_normalization_zero C).congr'
  filter_upwards [hC] with x hx
  rw [hx]

/-- Transfer to the actual `smallSum`, retaining the given logarithmic mean constant. -/
theorem tendsto_smallSum_of_root_means (f : ℤ[X]) {κ : ℝ}
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x))
    (hlog : Tendsto (fun x : ℝ =>
      (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ)) / Real.log x)
        atTop (𝓝 κ)) :
    Tendsto (fun x : ℝ => MiddleReduction975.smallSum f x / (x * Real.log x))
      atTop (𝓝 κ) := by
  have ht := (tendsto_algebraicSmallSum f hO hlog).add
    (smallSum_algebraic_normalized_error f hpos)
  simp only [add_zero] at ht
  apply ht.congr
  intro x
  ring

/-- Generic interface: `RootMeanInput` suffices for the positive small-divisor mean. -/
theorem exists_pos_smallSum_mean_of_rootMeanInput {f : ℤ[X]} (hroot : RootMeanInput f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ κ > (0 : ℝ),
      Tendsto (fun x : ℝ => MiddleReduction975.smallSum f x / (x * Real.log x))
        atTop (𝓝 κ) := by
  obtain ⟨κ, hκ, hO, hlog⟩ := hroot
  exact ⟨κ, hκ, tendsto_smallSum_of_root_means f hpos hO hlog⟩

/-- Unconditional positive small-divisor mean for every nonconstant irreducible
integer polynomial satisfying the problem's eventual-positivity hypothesis. -/
theorem exists_pos_smallSum_mean {f : ℤ[X]} (hf : Irreducible f)
    (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ κ > (0 : ℝ),
      Tendsto (fun x : ℝ => MiddleReduction975.smallSum f x / (x * Real.log x))
        atTop (𝓝 κ) :=
  exists_pos_smallSum_mean_of_rootMeanInput (rootMeanInput_of_irreducible hf hd) hpos

end RootMean975
