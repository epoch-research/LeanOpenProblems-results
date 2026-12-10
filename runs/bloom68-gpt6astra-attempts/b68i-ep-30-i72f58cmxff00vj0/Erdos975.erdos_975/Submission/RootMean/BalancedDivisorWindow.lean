import Submission.RootMean.SmallDivisorMean
import Submission.MiddleReduction

/-!
# Balanced divisor windows

The small/large divisor bijection works even when the cutoff is above the
square root. If the value is comparable to the square of the cutoff, the
signed pairing discrepancy is supported in a balanced window. Summing such
windows costs only a fixed number of complete congruence-root periods.
-/

set_option autoImplicit false

open Polynomial Filter Finset Asymptotics
open scoped Topology

namespace RootMean975

/-- Pairing at an arbitrary cutoff, with the discrepancy localized to a
balanced window. No assumption that the cutoff is below the square root is
made. -/
theorem card_divisors_sub_twice_small_le_window {m n C K : ℕ}
    (hn : 0 < n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hlow : n ^ 2 < K * m) (hupp : m ≤ n * (C * n)) :
    |(m.divisors.card : ℝ) -
      2 * ((DivisorPartition975.smallDivisors m n).card : ℝ)| ≤
        ((m.divisors.filter (fun d => n < K * d ∧ d ≤ C * n)).card : ℝ) := by
  let rest := m.divisors.filter (fun d => n < d)
  let large := DivisorPartition975.largeDivisors m n
  let window := m.divisors.filter (fun d => n < K * d ∧ d ≤ C * n)
  have hrest : rest ⊆ large ∪ window := by
    intro d hd
    obtain ⟨hdm, hnd⟩ := mem_filter.mp hd
    by_cases hl : m ≤ n * d
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hdm, hl⟩))
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hdm, ?_, ?_⟩))
      · exact hnd.trans_le (by simpa using Nat.mul_le_mul_right d hK)
      · exact Nat.le_of_mul_le_mul_left ((Nat.le_of_lt (Nat.lt_of_not_ge hl)).trans hupp) hn
  have hlarge : large ⊆ rest ∪ window := by
    intro d hd
    obtain ⟨hdm, hmd⟩ := mem_filter.mp hd
    by_cases hnd : n < d
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hdm, hnd⟩))
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hdm, ?_, ?_⟩))
      · by_contra h
        have hdn : K * d ≤ n := Nat.le_of_not_gt h
        have h1 := Nat.mul_le_mul_left K hmd
        have h2 := Nat.mul_le_mul_left n hdn
        nlinarith
      · exact (Nat.le_of_not_gt hnd).trans (by simpa using Nat.mul_le_mul_right n hC)
  have hR : (rest.card : ℝ) ≤ (large.card : ℝ) + (window.card : ℝ) := by
    exact_mod_cast (card_le_card hrest).trans (card_union_le _ _)
  have hL : (large.card : ℝ) ≤ (rest.card : ℝ) + (window.card : ℝ) := by
    exact_mod_cast (card_le_card hlarge).trans (card_union_le _ _)
  have hpart : ((DivisorPartition975.smallDivisors m n).card : ℝ) +
      (rest.card : ℝ) = (m.divisors.card : ℝ) := by
    have h := card_filter_add_card_filter_not (s := m.divisors) (fun d => d ≤ n)
    simp only [not_le] at h
    exact_mod_cast h
  have hpair : ((DivisorPartition975.smallDivisors m n).card : ℝ) =
      (large.card : ℝ) := by
    exact_mod_cast DivisorPartition975.card_small_eq_card_large m n
  change |(m.divisors.card : ℝ) -
      2 * ((DivisorPartition975.smallDivisors m n).card : ℝ)| ≤ (window.card : ℝ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Algebraic divisors in a balanced window. The lower condition is written
without division; in particular it excludes modulus zero. -/
def balancedDivisors (f : ℤ[X]) (C K n : ℕ) : Finset ℕ :=
  (Icc 1 (C * n)).filter (fun d => n < K * d ∧ (d : ℤ) ∣ f.eval (n : ℤ))

/-- Reversing a balanced-window sum leaves at most `K` complete periods for
each modulus. This is an elementary finite bound, valid for any polynomial. -/
theorem sum_balancedDivisors_le (f : ℤ[X]) (C K N : ℕ) :
    (∑ n ∈ Iic N, ((balancedDivisors f C K n).card : ℝ)) ≤
      (K : ℝ) * ∑ d ∈ Icc 1 (C * N), (rho f d : ℝ) := by
  classical
  have hrow (n : ℕ) (hn : n ∈ Iic N) :
      (balancedDivisors f C K n).card ≤
        ((Icc 1 (C * N)).filter
          (fun d => n < K * d ∧ (d : ℤ) ∣ f.eval (n : ℤ))).card := by
    apply card_le_card
    intro d hd
    obtain ⟨hdI, hd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hdI).1,
      (mem_Icc.mp hdI).2.trans (Nat.mul_le_mul_left C (mem_Iic.mp hn))⟩, hd⟩
  calc
    (∑ n ∈ Iic N, ((balancedDivisors f C K n).card : ℝ)) ≤
        ∑ n ∈ Iic N, (((Icc 1 (C * N)).filter
          (fun d => n < K * d ∧ (d : ℤ) ∣ f.eval (n : ℤ))).card : ℝ) := by
      exact sum_le_sum (fun n hn => by exact_mod_cast hrow n hn)
    _ = ∑ d ∈ Icc 1 (C * N),
        (((Iic N).filter (fun n => n < K * d ∧
          (d : ℤ) ∣ f.eval (n : ℤ))).card : ℝ) := by
      simp only [← sum_boole]
      exact sum_comm
    _ ≤ ∑ d ∈ Icc 1 (C * N), (K : ℝ) * (rho f d : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hsub : ((Iic N).filter (fun n => n < K * d ∧
          (d : ℤ) ∣ f.eval (n : ℤ))) ⊆
          (range (K * d)).filter (fun n => (d : ℤ) ∣ f.eval (n : ℤ)) := by
        intro n hn
        obtain ⟨_, hn, hroot⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr hn, hroot⟩
      have hc := card_le_card hsub
      rw [← Nat.count_eq_card_filter_range, periodic_count_mul (dvd_eval_periodic f d),
        count_roots_period f d hd0] at hc
      exact_mod_cast hc
    _ = _ := (mul_sum _ _ _).symm

/-- At a positive polynomial value, the natural divisor window is exactly the
algebraic congruence-root window. -/
lemma divisor_window_eq_balancedDivisors (f : ℤ[X]) (C K n : ℕ)
    (hpos : 1 ≤ f.eval (n : ℤ)) :
    (⌊f.eval (n : ℤ)⌋₊.divisors.filter (fun d => n < K * d ∧ d ≤ C * n)) =
      balancedDivisors f C K n := by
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
  simp only [balancedDivisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, hdn, hdC⟩
    refine ⟨⟨Nat.pos_of_mem_divisors hd, hdC⟩, hdn, ?_⟩
    rw [← heval, Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mem_divisors hd
  · rintro ⟨⟨_, hdC⟩, hdn, hd⟩
    refine ⟨Nat.mem_divisors.mpr ⟨?_, hne⟩, hdn, hdC⟩
    rw [← Int.natCast_dvd_natCast, heval]
    exact hd

/-- An eventual pointwise majorant controls partial sums up to a fixed
initial-segment constant. -/
lemma partial_sums_abs_le_of_eventually {a b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (h : ∀ᶠ n : ℕ in atTop, |a n| ≤ b n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x : ℝ in atTop,
      |∑ n ∈ Iic ⌊x⌋₊, a n| ≤ B + ∑ n ∈ Iic ⌊x⌋₊, b n := by
  classical
  let good : ℕ → ℝ := fun n => if |a n| ≤ b n then a n else 0
  have he : a =ᶠ[atTop] good := by
    filter_upwards [h] with n hn
    simp [good, hn]
  obtain ⟨B, hB⟩ := MiddleReduction975.partial_sum_difference_constant a good he
  refine ⟨|B|, abs_nonneg _, ?_⟩
  filter_upwards [hB] with x hx
  have hg : |∑ n ∈ Iic ⌊x⌋₊, good n| ≤ ∑ n ∈ Iic ⌊x⌋₊, b n := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n _
    dsimp only [good]
    split_ifs with hn
    · exact hn
    · simpa only [abs_zero] using hb n
  calc
    |∑ n ∈ Iic ⌊x⌋₊, a n| = |B + ∑ n ∈ Iic ⌊x⌋₊, good n| := by
      congr 1
      linarith
    _ ≤ |B| + |∑ n ∈ Iic ⌊x⌋₊, good n| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A linear root-count bound also bounds balanced windows at real cutoffs.
The dilation constant is arbitrary and fixed. -/
theorem balanced_window_sum_isBigO (f : ℤ[X]) (C K : ℕ) (hC : 1 ≤ C)
    (hO : (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop]
      (fun x : ℝ => x)) :
    (fun x : ℝ => ∑ n ∈ Iic ⌊x⌋₊, ((balancedDivisors f C K n).card : ℝ))
      =O[atTop] (fun x : ℝ => x) := by
  obtain ⟨D, hD, hDb⟩ := hO.exists_nonneg
  have hCR : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have ht : Tendsto (fun x : ℝ => (C : ℝ) * x) atTop atTop :=
    tendsto_id.const_mul_atTop hCR
  apply IsBigO.of_bound ((K : ℝ) * D * C)
  filter_upwards [ht.eventually hDb.bound, eventually_ge_atTop (0 : ℝ)] with x hxD hx
  have hs0 : 0 ≤ ∑ d ∈ Icc 1 ⌊(C : ℝ) * x⌋₊, (rho f d : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs : (∑ d ∈ Icc 1 ⌊(C : ℝ) * x⌋₊, (rho f d : ℝ)) ≤ D * ((C : ℝ) * x) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hs0,
      abs_of_nonneg (mul_nonneg hCR.le hx)] using hxD
  have hfloor : C * ⌊x⌋₊ ≤ ⌊(C : ℝ) * x⌋₊ := by
    apply (Nat.le_floor_iff (mul_nonneg hCR.le hx)).mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) hCR.le
  have hsum : (∑ d ∈ Icc 1 (C * ⌊x⌋₊), (rho f d : ℝ)) ≤
      ∑ d ∈ Icc 1 ⌊(C : ℝ) * x⌋₊, (rho f d : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact Icc_subset_Icc_right hfloor
    · intro d _ _
      exact Nat.cast_nonneg _
  have hw0 : 0 ≤ ∑ n ∈ Iic ⌊x⌋₊, ((balancedDivisors f C K n).card : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0, abs_of_nonneg hx]
  calc
    (∑ n ∈ Iic ⌊x⌋₊, ((balancedDivisors f C K n).card : ℝ)) ≤
        (K : ℝ) * ∑ d ∈ Icc 1 (C * ⌊x⌋₊), (rho f d : ℝ) :=
      sum_balancedDivisors_le f C K ⌊x⌋₊
    _ ≤ (K : ℝ) * (D * ((C : ℝ) * x)) :=
      mul_le_mul_of_nonneg_left (hsum.trans hs) (Nat.cast_nonneg _)
    _ = _ := by ring

end RootMean975
