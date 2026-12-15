import Submission.Base
import Submission.Mass
import Submission.SelCoeff

/-!
# Selberg weights for detecting exceptional columns

Use all squarefree indices up to `D = y^0.75`, which is strictly below `z`.
The square of the sieve is supported on divisors of pairwise lcms, hence
inside the range `seg (y^3)` of the variance estimate. Dividing by the
square of the mass gives a test with main term at most `1.5*y / log y`
on the common interval of length `1.05*y`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.DetectAux
open Real Finset Filter

/-- The sieve coefficients are unnormalized. Subtract the exact average
of the residue counts at the same time as normalizing them. -/
private lemma centered {S : Finset ℕ} {v f : ℕ → ℝ} {M N A : ℝ} (hM : 0 < M)
    (hA : M^2 * A ≤ ∑ m ∈ S, v m * f m) (hmain : ∑ m ∈ S, v m / m = M) :
    A - N/M ≤ ∑ m ∈ S, (v m / M^2) * (f m - N/m) := by
  calc
    _ ≤ (∑ m ∈ S, v m * f m) / M^2 - N/M :=
      sub_le_sub ((le_div_iff₀' (pow_pos hM _)).mpr hA) le_rfl
    _ = ((∑ m ∈ S, v m * f m) - N * ∑ m ∈ S, v m / m) / M^2 := by
      rw [hmain]
      field_simp
    _ = _ := by
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun m _ ↦ by ring

/-- A single test works simultaneously for all column shifts. -/
private lemma finite_test {D y : ℝ} (hD : 1 ≤ D) (hDD : D*D ≤ y^3)
    (hM : 0 < mass ((seg D).filter Squarefree))
    (ht : ∀ m ∈ seg (y^3), (m.divisors.card:ℝ)^2 ≤ y^(0.01:ℝ)) :
    ∃ w : ℕ → ℝ, (∀ m ∈ seg (y^3), |w m| ≤ y^(0.01:ℝ)) ∧
      ∀ (x : ℝ) (b : ℤ) (z : ℕ), D < z →
        col x b 1 z - (⌊x⌋₊:ℝ) / mass ((seg D).filter Squarefree) ≤
          ∑ m ∈ seg (y^3), w m * (countMod x b m - (⌊x⌋₊:ℝ)/m) := by
  let T := (seg D).filter Squarefree
  have h1 : 1 ∈ T := mem_filter.mpr ⟨by simpa using hD, squarefree_one⟩
  obtain ⟨v, hs, hv, hcol, hmain⟩ := sieveCoeffs T h1 (fun _ hd ↦ (mem_filter.mp hd).2)
  have hsup (m : ℕ) (hm : v m ≠ 0) : m ∈ seg (y^3) := by
    obtain ⟨i, hi, j, hj, hd⟩ := hs m hm
    obtain ⟨hi0, hiD⟩ := mem_seg.mp (mem_filter.mp hi).1
    obtain ⟨hj0, hjD⟩ := mem_seg.mp (mem_filter.mp hj).1
    have hdiv := hd.trans (Nat.lcm_dvd_mul i j)
    have hij := Nat.mul_pos hi0 hj0
    refine mem_seg.mpr ⟨Nat.pos_of_dvd_of_pos hdiv hij, ?_⟩
    calc
      _ ≤ (i:ℝ)*j := by exact_mod_cast Nat.le_of_dvd hij hdiv
      _ ≤ D*D := mul_le_mul hiD hjD (by positivity) (zero_le_one.trans hD)
      _ ≤ _ := hDD
  refine ⟨fun m ↦ v m / (mass T)^2, ?_, ?_⟩
  · intro m hm
    rw [abs_div, abs_sq, div_le_iff₀ (pow_pos hM _)]
    exact (hv m).trans (mul_le_mul_of_nonneg_right (ht m hm) (sq_nonneg _))
  · intro x b z hz
    have hpr (i : ℕ) (hi : i ∈ T) (p : ℕ) (hp : p ∈ i.primeFactors) : p < z := by
      have hpi : (p:ℝ) ≤ i := Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)
      exact Nat.cast_lt.mp ((hpi.trans (mem_seg.mp (mem_filter.mp hi).1).2).trans_lt hz)
    have hc := hcol x b 1 z hpr (fun _ hp ↦ (Nat.prime_of_mem_primesBelow hp).not_dvd_one)
      (seg (y^3)) hsup
    simp only [one_mul] at hc
    exact centered hM hc (hmain _ hsup)

private lemma divisor_bound : ∀ᶠ y : ℝ in atTop, ∀ m ∈ seg (y^3),
    (m.divisors.card:ℝ)^2 ≤ y^(0.01:ℝ) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually (log_divs (0.01/6) (by norm_num))]
    with y hy ht m hm
  calc
    _ ≤ ((y^3)^(0.01/6:ℝ))^2 := pow_le_pow_left₀ (by positivity) (ht m hm) _
    _ = y^(0.01:ℝ) := by
      rw [← rpow_natCast_mul hy, ← rpow_mul_natCast hy]
      congr 1
      norm_num

/-- The mass is at least `0.70 * log y`, leaving room between the normalized
main term and the threshold for exceptional columns. -/
lemma weights : ∀ᶠ y : ℝ in atTop,
    ∃ w : ℕ → ℝ, (∀ m ∈ seg (y^3), |w m| ≤ y^(0.01:ℝ)) ∧
      ∀ (b : ℤ) (z : ℕ), 2 ≤ z → 0.82 * log y ≤ log z →
        col (1.05*y) b 1 z - 1.5*y / log y ≤
          ∑ m ∈ seg (y^3), w m * (countMod (1.05*y) b m - (⌊1.05*y⌋₊:ℝ)/m) := by
  obtain ⟨B, hB⟩ := mass_interval
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (20*B),
    divisor_bound] with y hy hlarge ht
  have hy0 := zero_lt_one.trans hy
  have hlog := log_pos hy
  let D := y^(0.75:ℝ)
  have hD : 1 ≤ D := one_le_rpow hy.le (by norm_num)
  have hDD : D*D ≤ y^3 := by
    dsimp only [D]
    rw [← rpow_add hy0, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hy.le (by norm_num)
  have hlogD : log D = 0.75 * log y := log_rpow hy0 _
  have hM : 0.70 * log y ≤ mass ((seg D).filter Squarefree) := by
    linarith [(abs_le.mp (hB D hD)).1]
  have hM0 := lt_of_lt_of_le (by positivity : 0 < 0.70 * log y) hM
  obtain ⟨w, hw, hwc⟩ := finite_test hD hDD hM0 ht
  refine ⟨w, hw, fun b z hz hzlo ↦ ?_⟩
  have hz0 : (0:ℝ) < z := Nat.cast_pos.mpr (by omega)
  have hDz : D < z := (log_lt_log_iff (zero_lt_one.trans_le hD) hz0).mp (by linarith)
  refine le_trans (sub_le_sub_left ?_ _) (hwc _ b z hDz)
  calc
    _ ≤ 1.05*y / (0.70 * log y) :=
      div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hM
    _ = _ := by ring

end E970.RatCol.DetectAux
