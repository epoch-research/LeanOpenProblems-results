import Submission.ZDiagSupport

/-!
# Paying for large-prime overlaps

In either sum (over `m` or over `|h|`) we may expand the charge by summing
over all subsets of the overlapping primes. For denominators each subset
is paid for by `Sparse`; for numerators it forces divisibility by a large
product, giving the same saving in the harmonic sum.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.ZDiag
open Finset Real

variable {T P : ℝ} {c m : ℕ} {S U : Finset ℕ} {v : ℕ → ℝ}

/-- Bound the charge by considering all possible sets `B` of shared primes
and retaining, in particular, the term for the full intersection. -/
private lemma sum_cost_le {I : Finset ℕ} {w : ℕ → ℝ} {M : ℝ} (ht : 0 < T)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hs : ∀ B ⊆ U, ∑ i ∈ I with B ⊆ big T i, w i * T^(10 * B.card) ≤ M) :
    ∑ i ∈ I, w i * cost T U (big T i) ≤ 2^U.card * M := by
  calc
    _ ≤ ∑ i ∈ I, ∑ B ∈ U.powerset with B ⊆ big T i, w i * T^(10 * B.card) := by
      refine sum_le_sum fun i hi ↦ ?_
      exact single_le_sum (f := fun B : Finset ℕ ↦ w i * T^(10 * B.card))
        (fun _ _ ↦ mul_nonneg (hw i hi) (by positivity))
        (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, inter_subset_right⟩)
    _ = ∑ B ∈ U.powerset, ∑ i ∈ I with B ⊆ big T i, w i * T^(10 * B.card) := by
      simp_rw [sum_filter]; rw [sum_comm]
    _ ≤ ∑ _ ∈ U.powerset, M := sum_le_sum fun B hB ↦ hs B (mem_powerset.mp hB)
    _ = _ := by simp [card_powerset]

/-- The overlap with the current denominator costs at most a factor `2^#U`
in the sparse mass. -/
lemma sparse_cost (ht : 0 < T) (hU : (2:ℝ)^U.card ≤ T) (hv : Sparse T S v) :
    ∑ m ∈ S, v m * cost T U (big T m) ≤ T^2 := by
  calc
    _ ≤ 2^U.card * T := by
      refine sum_cost_le ht hv.1 fun B _ ↦ ?_
      rw [← sum_mul]
      exact (le_div_iff₀ (by positivity)).mp (hv.2 B)
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hU ht.le

/-- Restricting a harmonic sum to multiples of `d` saves a factor `d`:
map each such `n` injectively to `n / d` in the original interval. -/
private lemma sum_multiples_le {y : ℝ} {d : ℕ} (hy : 1 ≤ y) (hd : 0 < d)
    (hS : S ⊆ Icc 1 ⌊y⌋₊) (hdiv : ∀ n ∈ S, d ∣ n) :
    ∑ n ∈ S, (d : ℝ) / n ≤ 1 + log y := by
  have hi : Set.InjOn (fun n : ℕ ↦ n / d) ↑S := by
    intro a ha b hb he
    exact (Nat.mul_div_cancel' (hdiv a ha)).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (hdiv b hb)))
  have hs : S.image (· / d) ⊆ Icc 1 ⌊y⌋₊ := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (hS hn)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ (hdiv n hn)) hd,
      (Nat.div_le_self n d).trans hn₂⟩
  calc
    _ = ∑ k ∈ S.image (· / d), 1 / (k : ℝ) := by
      rw [sum_image hi]
      refine sum_congr rfl fun n hn ↦ ?_
      have he : (n:ℝ) = (d:ℝ) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hdiv n hn)).symm
      rw [he, ← div_div, div_self (by positivity)]
    _ ≤ ∑ k ∈ Icc 1 ⌊y⌋₊, 1 / (k : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity
    _ ≤ _ := by
      simpa only [one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_floor_le_one_add_log y hy

private lemma positive_cost (ht : 0 < T) (hP : 1 < P) (m : ℕ) :
    ∑ h ∈ Icc 1 ⌊2*P⌋₊, 1 / (h:ℝ) * cost T (big T m) (big T h) ≤
      2^(big T m).card * (1 + log (2*P)) := by
  refine sum_cost_le ht (fun _ _ ↦ by positivity) fun B hB ↦ ?_
  let d := ∏ p ∈ B, p
  have hd : 0 < d := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (pow_le_prod hB))
  calc
    _ ≤ ∑ h ∈ Icc 1 ⌊2*P⌋₊ with B ⊆ big T h, (d:ℝ) / h := by
      refine sum_le_sum fun h _ ↦ ?_
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (pow_le_prod hB) (by positivity)
    _ ≤ _ := sum_multiples_le (by linarith) hd (filter_subset _ _)
      fun _ hh ↦ prod_dvd (mem_filter.mp hh).2

private lemma sum_natAbs (N : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ (Icc (-(N:ℤ)) (N:ℤ)).erase 0, f h.natAbs = 2 * ∑ n ∈ Icc 1 N, f n := by
  have he : (Icc (-(N:ℤ)) (N:ℤ)).erase 0 = Icc (-(N:ℤ)) (-1) ∪ Icc 1 (N:ℤ) := by
    ext h; simp only [mem_erase, mem_union, mem_Icc]; omega
  have hd : Disjoint (Icc (-(N:ℤ)) (-1)) (Icc 1 (N:ℤ)) := by
    simp only [disjoint_left, mem_Icc]; omega
  rw [he, sum_union hd, two_mul]
  congr 1
  · refine sum_bij' (fun h _ ↦ h.natAbs) (fun n _ ↦ -(n:ℤ)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    all_goals simp only [mem_Icc]; intros; omega
  · refine sum_bij' (fun h _ ↦ h.natAbs) (fun n _ ↦ (n:ℤ)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    all_goals simp only [mem_Icc]; intros; omega

/-- The growth only needs to be polynomial in `T`, since `P ≤ T^c`. -/
private lemma two_log_le (hT : 1 < T) (hc : 2 * ((c:ℝ) + 2) ≤ T) (hP : 1 < P)
    (hp : P ≤ T^c) : 2 * (1 + log (2*P)) ≤ T^2 := by
  have ht := zero_lt_one.trans hT
  calc
    _ ≤ 2 * (1 + log (2*T^c)) := by gcongr
    _ = 2 * (1 + (log 2 + c * log T)) := by rw [log_mul (by norm_num) (by positivity), log_pow]
    _ ≤ 2 * ((c:ℝ) + 2) * T := by
      have h := mul_le_mul_of_nonneg_left (log_le_self ht.le) (Nat.cast_nonneg (α := ℝ) c)
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hc ht.le

/-- Total numerator charge for a fixed `m`, including both signs of `h`. -/
lemma numerator_cost (hT : 1 < T) (hc : (2:ℝ)^c ≤ T) (hc' : 2 * ((c:ℝ) + 2) ≤ T)
    (hP : 1 < P) (hp : P ≤ T^c) (hm : m ∈ seg (T^c)) :
    ∑ h ∈ (Icc (-(⌊2*P⌋₊:ℤ)) (⌊2*P⌋₊:ℤ)).erase 0,
      1 / (h.natAbs:ℝ) * cost T (big T m) (big T h.natAbs) ≤ T^3 := by
  rw [sum_natAbs _ (fun n ↦ 1 / (n:ℝ) * cost T (big T m) (big T n))]
  calc
    _ ≤ 2 * (2^(big T m).card * (1 + log (2*P))) :=
      mul_le_mul_of_nonneg_left (positive_cost (zero_lt_one.trans hT) hP m) (by norm_num)
    _ = 2^(big T m).card * (2 * (1 + log (2*P))) := by ring
    _ ≤ 2^(big T m).card * T^2 :=
      mul_le_mul_of_nonneg_left (two_log_le hT hc' hP hp) (by positivity)
    _ ≤ T * T^2 := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_big_le hT hm)).trans hc) (sq_nonneg _)
    _ = _ := by ring

end E970.Zip.ZDiag
