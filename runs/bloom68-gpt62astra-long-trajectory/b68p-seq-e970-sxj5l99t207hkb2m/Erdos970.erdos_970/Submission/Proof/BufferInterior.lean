import Submission.Proof.BufferUnits

/-! # Continuing rows of the buffered descent

The complement of the strict last-row test includes equality. On these rows the
child inherits the buffer at its actual cut `p`. The tilted unit contracts even
on an arbitrary subset of the larger, unbuffered interior.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real
noncomputable section

/-- Inside the edge pool the continuing side of the stop test is closed. -/
theorem notMem_lastRows_iff {T V s H : ℝ} {p : ℕ} (he : p ∈ edgeChildren T V s) :
    p ∉ lastRows T V s H ↔ 3 * log p + H ≤ log T := by
  simp only [lastRows, mem_filter, he, true_and, not_lt]

/-- Data needed to recurse at the strict child prefix. -/
structure ContinuingGeometry (T V s H : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  interior : p ∈ interiorChildren T V s
  param_le : childParam T p ≤ V
  two_le_length : 2 ≤ T / p
  length_le : T / p ≤ T
  cut : (T / p) ^ (1 / childParam T p) = (p : ℝ)
  buffer : buffered (T / p) (childParam T p) H
  half_log : ∀ {Y : ℝ}, Y ≤ log T → Y / 2 ≤ log (T / p)

theorem ContinuingGeometry.two_le_param {T V s H : ℝ} {p : ℕ} (g : ContinuingGeometry T V s H p) :
    2 ≤ childParam T p := (mem_filter.mp g.interior).2

theorem ContinuingGeometry.prefix {T V s H : ℝ} {p : ℕ} (g : ContinuingGeometry T V s H p) :
    PrefixAt ((T / p) ^ (1 / childParam T p)) (Nat.primesBelow p) := by
  rw [g.cut]; exact prefixAt_strict p

/-- No parent buffer or large-cut hypothesis is needed for a continuing row:
`3 * log p + H ≤ log T` gives the full child buffer, including equality. -/
theorem continuing_geometry {T V s H : ℝ} {p : ℕ} (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V)
    (hH : 0 ≤ H) (he : p ∈ edgeChildren T V s) (hp : p ∉ lastRows T V s H) :
    ContinuingGeometry T V s H p := by
  have hroom := (notMem_lastRows_iff he).mp hp
  obtain ⟨hpr, _, hvV⟩ := (mem_edgeChildren_param_iff hT hs hsV).mp he
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hlogp := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : 1 < (p : ℝ))
  have hv : 2 ≤ childParam T p := by
    rw [childParam, le_sub_iff_add_le, le_div_iff₀ hlogp]
    linarith only [hroom, hH]
  have hv₁ := one_le_two.trans hv
  have hcut := child_cut_eq_prime hT hpr (zero_lt_one.trans_le hv₁)
  have hT₀ := zero_lt_one.trans hT
  refine {
    prime := hpr
    interior := mem_filter.mpr ⟨he, hv⟩
    param_le := by linarith only [hvV]
    two_le_length := (Nat.ofNat_le_cast.mpr hpr.two_le : (2 : ℝ) ≤ p).trans (prime_le_child_length hT hpr hv₁)
    length_le := div_le_self hT₀.le (Nat.one_le_cast.mpr hpr.one_le)
    cut := hcut
    buffer := ?_
    half_log := fun hY => (div_le_div_of_nonneg_right hY (by norm_num)).trans
      (half_log_le_log_child_length hT hpr hv₁) }
  rw [buffered, ← log_rpow (div_pos hT₀ hp₀), hcut, log_div hT₀.ne' hp₀.ne']
  linarith only [hroom]

/-- At a node with `log T ≤ L`, the tilt dominates the ordinary weighted secondary unit. -/
theorem secondaryUnit_mul_wt_le_unit {L T s : ℝ} (hT : 1 < T) (hL : log T ≤ L) :
    secondaryUnit T * wt s ≤ unit L T s := by
  have hF : 0 ≤ secondaryUnit T := div_nonneg (zero_lt_one.trans hT).le (sq_nonneg _)
  have hf := one_le_rpow ((one_le_div (log_pos hT)).mpr hL) (by norm_num : (0 : ℝ) ≤ 1 / 100)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF hf) (wt_pos s).le

/-- Every interior child keeps at least two thirds of the parent log length.
Positivity of the ratio is recorded for taking its real power. -/
theorem interior_log_ratio {T V s : ℝ} {p : ℕ} (hT : 1 < T) (hp : p ∈ interiorChildren T V s) :
    0 < log T / log (T / p) ∧ log T / log (T / p) ≤ 3 / 2 := by
  obtain ⟨he, hv⟩ := mem_filter.mp hp
  have hpr := (mem_edgeChildren.mp he).1
  have hlogp := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : 1 < (p : ℝ))
  have h2p : 2 * log p ≤ log (T / p) := by
    rw [log_child_length hT hpr]
    exact mul_le_mul_of_nonneg_right hv hlogp.le
  have ht := (mul_pos (by norm_num : (0 : ℝ) < 2) hlogp).trans_le h2p
  refine ⟨div_pos (log_pos hT) ht, (div_le_iff₀ ht).mpr ?_⟩
  linarith only [h2p, log_div (zero_lt_one.trans hT).ne' (Nat.cast_ne_zero.mpr hpr.ne_zero : (p : ℝ) ≠ 0)]

/-- The hundredth power reduces the strict contraction margin to rational arithmetic. -/
theorem interior_factor_lt : (199 / 200 : ℝ) * (3 / 2 : ℝ) ^ (1 / 100 : ℝ) < 9999 / 10000 := by
  rw [mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 199 / 200), one_div,
    rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num [rpow_ofNat]

/-- Uniform contraction of the tilted units on **any subset** of the interior.
Only the ratio of log lengths enters the extra factor; `L` need not dominate `log T`. -/
theorem interior_unit_contraction {L T V s : ℝ} {R : Finset ℕ} (hT : 1 < T) (hs : 2 ≤ s)
    (hsV : s ≤ V) (hy : discreteThreshold ≤ T ^ (1 / V)) (hR : R ⊆ interiorChildren T V s) (hL : 0 < L) :
    (∑ p ∈ R, unit L (T / p) (childParam T p)) ≤ (9999 / 10000) * unit L T s := by
  let K := (3 / 2 : ℝ) ^ (1 / 100 : ℝ)
  let A := (L / log T) ^ (1 / 100 : ℝ)
  let m (p : ℕ) := secondaryUnit (T / p) / secondaryUnit T * wt (childParam T p)
  have hlog := log_pos hT
  have hbase := (div_pos hL hlog).le
  have hA : 0 ≤ A := rpow_nonneg hbase _
  have hK : 0 ≤ K := rpow_nonneg (by norm_num) _
  have hF : 0 < secondaryUnit T := div_pos (zero_lt_one.trans hT) (sq_pos_of_pos hlog)
  have htilt : 0 ≤ tilt L T := mul_nonneg hF.le hA
  have hm (p : ℕ) : 0 ≤ m p := by
    have ht : 0 ≤ T / p := div_nonneg (zero_lt_one.trans hT).le (Nat.cast_nonneg _)
    exact mul_nonneg (div_nonneg (div_nonneg ht (sq_nonneg _)) hF.le) (wt_pos _).le
  have hmass : ∑ p ∈ R, m p ≤ (199 / 200) * wt s :=
    (sum_le_sum_of_subset_of_nonneg hR (fun p _ _ => hm p)).trans (Edge.unit_contraction hT hs hsV hy).2
  calc
    _ ≤ (∑ p ∈ R, m p) * (tilt L T * K) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hr₀, hr⟩ := interior_log_ratio hT (hR hp)
      have hinf : (L / log (T / p)) ^ (1 / 100 : ℝ) ≤ A * K := by
        rw [← div_mul_div_cancel₀ (a := L) (c := log (T / p)) hlog.ne', mul_rpow hbase hr₀.le]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow hr₀.le hr (by norm_num)) hA
      have hcancel : m p * secondaryUnit T = secondaryUnit (T / p) * wt (childParam T p) := by
        unfold m
        rw [mul_right_comm, div_mul_cancel₀ _ hF.ne']
      calc
        unit L (T / p) (childParam T p) = (m p * secondaryUnit T) * (L / log (T / p)) ^ (1 / 100 : ℝ) := by
          rw [hcancel]; exact mul_right_comm ..
        _ ≤ (m p * secondaryUnit T) * (A * K) := mul_le_mul_of_nonneg_left hinf (mul_nonneg (hm p) hF.le)
        _ = m p * (tilt L T * K) := by change _ = m p * (secondaryUnit T * A * K); simp only [mul_assoc]
    _ ≤ ((199 / 200) * wt s) * (tilt L T * K) := mul_le_mul_of_nonneg_right hmass (mul_nonneg htilt hK)
    _ = ((199 / 200) * K) * unit L T s := by unfold unit; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right interior_factor_lt.le (mul_nonneg htilt (wt_pos s).le)

end
end Erdos970.Research.Brun.Edge.Buffer
