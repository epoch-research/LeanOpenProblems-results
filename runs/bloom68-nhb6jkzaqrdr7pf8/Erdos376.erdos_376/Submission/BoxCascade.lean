import Submission.HalfCylinder
import Submission.Repulsion
import Submission.CosineOrtho

/-!
# Box-Filtered Staircase & Multiscale Cascade

This module establishes the fundamental algebraic and analytic identities for the
box-filtered Cantor staircase `boxStaircase b l n` and the multiscale cascade:
1. Exact base-0 identity: `boxStaircase b 0 n = if LowDigits b n then 1 else 0`.
2. Exact block-decomposition and double-good invariance: if `LowDigits b (n / b^l)` and
   `LowDigits b (n / b^l + 1)`, then `boxStaircase b l n = 1`.
3. Exact top-scale identity: for `n < 2 * b^l`, `boxStaircase b l n = 1`.
4. Exact one-step renormalization recurrence:
   `r_b * boxStaircase b (l + 1) n = ∑ d ∈ range b, boxStaircase b l (n + d * b^l)`.
5. Maximum-of-Cascade Bootstrap Lemma (`cascade_bootstrap`).
-/

namespace Erdos376

open Finset

open Classical in
/-- Raw integer count of elements in `[0, b^l)` whose sum with `n` has low base-`b` digits. -/
noncomputable def boxCount (b l n : ℕ) : ℕ :=
  ((Finset.range (b ^ l)).filter (fun r => LowDigits b (n + r))).card

/-- Normalized box-filtered staircase:
`boxStaircase b l n = ((b + 1) / 2)^{-l} * #{r < b^l | LowDigits b (n + r)}`. -/
noncomputable def boxStaircase (b l n : ℕ) : ℝ :=
  (boxCount b l n : ℝ) / (((b + 1) / 2 : ℕ) : ℝ) ^ l

open Classical in
@[simp]
theorem boxCount_zero (b n : ℕ) :
    boxCount b 0 n = if LowDigits b n then 1 else 0 := by
  simp [boxCount, Finset.range_one, Finset.filter_singleton]
  split_ifs <;> simp

open Classical in
@[simp]
theorem boxStaircase_zero (b n : ℕ) :
    boxStaircase b 0 n = if LowDigits b n then 1 else 0 := by
  simp [boxStaircase]

theorem boxCount_nonneg (b l n : ℕ) : 0 ≤ boxStaircase b l n := by
  unfold boxStaircase
  positivity

/-- One-step renormalization of `boxCount`:
tiling `[0, b^(l+1))` by `d * b^l + r` with `d ∈ [0, b)` and `r ∈ [0, b^l)`. -/
theorem boxCount_succ (b l n : ℕ) :
    boxCount b (l + 1) n = ∑ d ∈ Finset.range b, boxCount b l (n + d * b ^ l) := by
  classical
  unfold boxCount
  symm
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun (p : Σ _ : ℕ, ℕ) _ => p.1 * b ^ l + p.2) ?_ ?_ ?_
  · intro ⟨d, r⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢
    rcases hp with ⟨hd, hr, hlow⟩
    refine ⟨?_, ?_⟩
    · calc d * b ^ l + r < d * b ^ l + b ^ l := by omega
        _ = (d + 1) * b ^ l := by ring
        _ ≤ b * b ^ l := Nat.mul_le_mul_right (b ^ l) hd
        _ = b ^ (l + 1) := by rw [pow_succ, Nat.mul_comm]
    · have heq : n + (d * b ^ l + r) = n + d * b ^ l + r := by omega
      rwa [heq]
  · intro ⟨d1, r1⟩ hp1 ⟨d2, r2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp1 hp2
    have hr1 : r1 < b ^ l := hp1.2.1
    have hr2 : r2 < b ^ l := hp2.2.1
    have hbl : 0 < b ^ l := by omega
    have hd : d1 = d2 := by
      have h1 : (d1 * b ^ l + r1) / b ^ l = d1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hbl, Nat.div_eq_of_lt hr1, add_zero]
      have h2 : (d2 * b ^ l + r2) / b ^ l = d2 := by
        rw [Nat.mul_comm, Nat.mul_add_div hbl, Nat.div_eq_of_lt hr2, add_zero]
      have hdiv := congrArg (· / b ^ l) heq
      dsimp at hdiv
      omega
    dsimp at heq
    subst hd
    have hr : r1 = r2 := by omega
    subst hr
    rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hx_lt, hlow⟩
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · simp [zero_pow (by omega)] at hx_lt
      · exact hpos
    have hbl : 0 < b ^ l := pow_pos hb0 l
    refine ⟨⟨x / b ^ l, x % b ^ l⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      refine ⟨?_, Nat.mod_lt x hbl, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hbl, Nat.mul_comm, ← pow_succ]
        exact hx_lt
      · have heq : n + x / b ^ l * b ^ l + x % b ^ l = n + x := by
          have := Nat.div_add_mod x (b ^ l)
          linarith
        rwa [heq]
    · have := Nat.div_add_mod x (b ^ l)
      linarith

/-- Exact block-split identity for `boxCount`:
For `n = q * b^l + u` with `u < b^l`, `boxCount b l n` splits into `r < b^l - u` (in block `q`)
and `r ≥ b^l - u` (in block `q + 1`). -/
theorem boxCount_eq_of_double_good {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) (l n : ℕ)
    (hq0 : LowDigits b (n / b ^ l)) (hq1 : LowDigits b (n / b ^ l + 1)) :
    boxCount b l n = ((b + 1) / 2) ^ l := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hbl : 0 < b ^ l := Nat.pos_of_ne_zero (by positivity)
  rw [← card_lowDigitsSet hb3 hbodd l]
  unfold boxCount LowDigitsSet
  set u := n % b ^ l
  set q := n / b ^ l
  have hu : u < b ^ l := Nat.mod_lt n hbl
  have hn_eq : n = u + b ^ l * q := by
    dsimp [u, q]
    have := Nat.div_add_mod n (b ^ l)
    linarith
  refine Finset.card_bij (fun r _ => (n + r) % b ^ l) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hbl, (lowDigits_mod_and_div_iff hb2 l (n + r)).mp hr.2 |>.1⟩
  · intro r1 hr1 r2 hr2 hmod
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hmeq : n + r1 ≡ n + r2 [MOD b ^ l] := hmod
    have hr_meq : r1 ≡ r2 [MOD b ^ l] := Nat.ModEq.add_left_cancel' n hmeq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hr_meq
    exact hr_meq
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with ⟨hs_lt, hlow_s⟩
    by_cases hsu : u ≤ s
    · refine ⟨s - u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hsub_le : s - u ≤ s := Nat.sub_le s u
        have hnr : n + (s - u) = s + b ^ l * q := by omega
        refine ⟨by omega, ?_⟩
        rw [hnr, lowDigits_add_mul_pow_iff hb2 hs_lt]
        exact ⟨hlow_s, hq0⟩
      · have hnr : n + (s - u) = s + b ^ l * q := by omega
        rw [hnr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
    · refine ⟨b ^ l + s - u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hsub : b ^ l + s - u + u = b ^ l + s := Nat.sub_add_cancel (by omega)
        have hnr : n + (b ^ l + s - u) = s + b ^ l * (q + 1) := by linarith
        refine ⟨by omega, ?_⟩
        rw [hnr, lowDigits_add_mul_pow_iff hb2 hs_lt]
        exact ⟨hlow_s, hq1⟩
      · have hsub : b ^ l + s - u + u = b ^ l + s := Nat.sub_add_cancel (by omega)
        have hnr : n + (b ^ l + s - u) = s + b ^ l * (q + 1) := by linarith
        rw [hnr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]

/-- Double-good invariance of `boxStaircase`: if both `n / b^l` and `n / b^l + 1` are in
`LowDigits b`, then `boxStaircase b l n = 1` identically! -/
theorem boxStaircase_eq_one_of_double_good {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) (l n : ℕ)
    (hq0 : LowDigits b (n / b ^ l)) (hq1 : LowDigits b (n / b ^ l + 1)) :
    boxStaircase b l n = 1 := by
  unfold boxStaircase
  rw [boxCount_eq_of_double_good hb3 hbodd l n hq0 hq1]
  have hpos : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) ^ l := by
    have : 0 < (b + 1) / 2 := by omega
    positivity
  push_cast
  exact div_self (ne_of_gt hpos)

/-- Top-scale identity: for any odd `b ≥ 3` and any `n < b^l`, `boxStaircase b l n = 1`. -/
theorem boxStaircase_eq_one_of_lt_pow {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) {l n : ℕ}
    (hn : n < b ^ l) :
    boxStaircase b l n = 1 := by
  apply boxStaircase_eq_one_of_double_good hb3 hbodd l n
  · rw [Nat.div_eq_of_lt hn]
    exact lowDigits_zero b
  · rw [Nat.div_eq_of_lt hn, zero_add]
    have hb2 : 2 ≤ b := by omega
    rw [lowDigits_iff_digitAt hb2]
    intro i
    unfold digitAt
    rcases i with _ | i
    · simp only [pow_zero, Nat.div_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hgt : 1 < b ^ (i + 1) := by
        calc 1 < b := by omega
          _ = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt hgt, Nat.zero_mod]
      omega

/-- **Maximum-of-Cascade Bootstrap Lemma**:
If a finite sequence `S : ℕ → ℝ` satisfies `|S k - S (k + 1)| ≤ δ k * S (f k)` for all `k < K`
with `f k ≤ K`, `δ k ≥ 0`, and `∑ k ∈ range K, δ k ≤ 1 / 3`, and `0 ≤ S K`, then
`S 0 ≥ (2 / 3) * S K`. -/
theorem cascade_bootstrap {K : ℕ} (S : ℕ → ℝ) (δ : ℕ → ℝ) (f : ℕ → ℕ)
    (hK_nonneg : 0 ≤ S K)
    (hf : ∀ k < K, f k ≤ K)
    (hδ_nonneg : ∀ k < K, 0 ≤ δ k)
    (hstep : ∀ k < K, |S k - S (k + 1)| ≤ δ k * S (f k))
    (hsum : ∑ k ∈ Finset.range K, δ k ≤ 1 / 3) :
    (2 / 3 : ℝ) * S K ≤ S 0 := by
  have hne : (Finset.range (K + 1)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.range (K + 1)) S hne
  simp only [Finset.mem_range] at hj_mem
  set M := S j_max
  have hle_M : ∀ j ≤ K, S j ≤ M := fun j hj =>
    hj_max j (Finset.mem_range.mpr (by omega))
  have hM_nonneg : 0 ≤ M := le_trans hK_nonneg (hle_M K (le_refl K))
  have hstep_M : ∀ k < K, |S k - S (k + 1)| ≤ δ k * M := by
    intro k hk
    have hfk : S (f k) ≤ M := hle_M (f k) (hf k hk)
    have hδk : 0 ≤ δ k := hδ_nonneg k hk
    nlinarith [hstep k hk]
  have hdiff_le : ∀ b ≤ K, |S 0 - S b| ≤ (1 / 3 : ℝ) * M := by
    intro b hbK
    have htel : S 0 - S b = ∑ k ∈ Finset.range b, (S k - S (k + 1)) := by
      induction b with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [ih (by omega)]
    rw [htel]
    calc |∑ k ∈ Finset.range b, (S k - S (k + 1))|
        ≤ ∑ k ∈ Finset.range b, |S k - S (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range b, δ k * M := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_range] at hk
          exact hstep_M k (by omega)
      _ ≤ ∑ k ∈ Finset.range K, δ k * M := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_mono hbK
          · intro k hk _
            exact mul_nonneg (hδ_nonneg k (Finset.mem_range.mp hk)) hM_nonneg
      _ = (∑ k ∈ Finset.range K, δ k) * M := by rw [← Finset.sum_mul]
      _ ≤ (1 / 3 : ℝ) * M := mul_le_mul_of_nonneg_right hsum hM_nonneg
  have hj : |S 0 - M| ≤ (1 / 3 : ℝ) * M := hdiff_le j_max (by omega)
  have hK : S K ≤ M := hle_M K (le_refl K)
  linarith [abs_le.mp hj]

/-- **One-Sided Maximum-of-Cascade Bootstrap Lemma**:
If a finite sequence `S : ℕ → ℝ` satisfies `S (k + 1) - S k ≤ δ k * S (f k)` for all `k < K`
with `f k ≤ K`, `δ k ≥ 0`, `∑ k ∈ range K, δ k ≤ 1 / 3`, and `0 ≤ S K`, then
`(2 / 3) * S K ≤ S 0`. -/
theorem cascade_bootstrap_one_sided {K : ℕ} (S : ℕ → ℝ) (δ : ℕ → ℝ) (f : ℕ → ℕ)
    (hK_nonneg : 0 ≤ S K)
    (hf : ∀ k < K, f k ≤ K)
    (hδ_nonneg : ∀ k < K, 0 ≤ δ k)
    (hstep : ∀ k < K, S (k + 1) - S k ≤ δ k * S (f k))
    (hsum : ∑ k ∈ Finset.range K, δ k ≤ 1 / 3) :
    (2 / 3 : ℝ) * S K ≤ S 0 := by
  have hne : (Finset.range (K + 1)).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image (Finset.range (K + 1)) S hne
  simp only [Finset.mem_range] at hj_mem
  set M := S j_max
  have hle_M : ∀ j ≤ K, S j ≤ M := fun j hj =>
    hj_max j (Finset.mem_range.mpr (by omega))
  have hM_nonneg : 0 ≤ M := le_trans hK_nonneg (hle_M K (le_refl K))
  have hstep_M : ∀ k < K, S (k + 1) - S k ≤ δ k * M := by
    intro k hk
    have hfk : S (f k) ≤ M := hle_M (f k) (hf k hk)
    have hδk : 0 ≤ δ k := hδ_nonneg k hk
    nlinarith [hstep k hk]
  have hdiff_le : ∀ b ≤ K, S b - S 0 ≤ (1 / 3 : ℝ) * M := by
    intro b hbK
    have htel : S b - S 0 = ∑ k ∈ Finset.range b, (S (k + 1) - S k) := by
      induction b with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith [ih (by omega)]
    rw [htel]
    calc ∑ k ∈ Finset.range b, (S (k + 1) - S k)
        ≤ ∑ k ∈ Finset.range b, δ k * M := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_range] at hk
          exact hstep_M k (by omega)
      _ ≤ ∑ k ∈ Finset.range K, δ k * M := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_mono hbK
          · intro k hk _
            exact mul_nonneg (hδ_nonneg k (Finset.mem_range.mp hk)) hM_nonneg
      _ = (∑ k ∈ Finset.range K, δ k) * M := by rw [← Finset.sum_mul]
      _ ≤ (1 / 3 : ℝ) * M := mul_le_mul_of_nonneg_right hsum hM_nonneg
  have hj : M - S 0 ≤ (1 / 3 : ℝ) * M := hdiff_le j_max (by omega)
  have hK : S K ≤ M := hle_M K (le_refl K)
  linarith

/-- Upper bound on `boxCount b l n`: for any `n`, the window `[n, n + b^l)` contains at most
`((b + 1) / 2)^l` elements with low base-`b` digits, since `r ↦ (n + r) % b^l` injects into
`LowDigitsSet b l`. -/
theorem boxCount_le {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) (l n : ℕ) :
    boxCount b l n ≤ ((b + 1) / 2) ^ l := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hbl : 0 < b ^ l := Nat.pos_of_ne_zero (by positivity)
  rw [← card_lowDigitsSet hb3 hbodd l]
  unfold boxCount LowDigitsSet
  refine Finset.card_le_card_of_injOn (fun r => (n + r) % b ^ l) ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨Nat.mod_lt _ hbl, (lowDigits_mod_and_div_iff hb2 l (n + r)).mp hr.2 |>.1⟩
  · intro r1 hr1 r2 hr2 hmod
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hmeq : n + r1 ≡ n + r2 [MOD b ^ l] := hmod
    have hr_meq : r1 ≡ r2 [MOD b ^ l] := Nat.ModEq.add_left_cancel' n hmeq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hr_meq
    exact hr_meq

/-- Upper bound `boxStaircase b l n ≤ 1` for all `n`. -/
theorem boxStaircase_le_one {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) (l n : ℕ) :
    boxStaircase b l n ≤ 1 := by
  unfold boxStaircase
  have hpos : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) ^ l := by
    have : 0 < (b + 1) / 2 := by omega
    positivity
  rw [div_le_one hpos]
  exact_mod_cast boxCount_le hb3 hbodd l n

/-- Density-normalized box average: `boxDensity b l n = boxCount b l n / b^l`. -/
noncomputable def boxDensity (b l n : ℕ) : ℝ :=
  (boxCount b l n : ℝ) / (b : ℝ) ^ l

open Classical in
@[simp]
theorem boxDensity_zero (b n : ℕ) :
    boxDensity b 0 n = if LowDigits b n then 1 else 0 := by
  simp [boxDensity]

theorem boxDensity_nonneg (b l n : ℕ) : 0 ≤ boxDensity b l n := by
  unfold boxDensity
  positivity

/-- Exact moving-average renormalization of `boxDensity`:
`boxDensity b (l + 1) n = (∑ d ∈ range b, boxDensity b l (n + d * b^l)) / b`. -/
theorem boxDensity_succ (b l n : ℕ) :
    boxDensity b (l + 1) n = (∑ d ∈ Finset.range b, boxDensity b l (n + d * b ^ l)) / (b : ℝ) := by
  unfold boxDensity
  rw [boxCount_succ, Nat.cast_sum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, pow_succ', mul_inv]
  ring

/-- Top-scale identity for `boxDensity`: for `n < b^l`, `boxDensity b l n = (((b+1)/2) / b)^l`. -/
theorem boxDensity_eq_of_lt_pow {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b) {l n : ℕ}
    (hn : n < b ^ l) :
    boxDensity b l n = ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l := by
  unfold boxDensity
  have h1 : LowDigits b (n / b ^ l) := by
    rw [Nat.div_eq_of_lt hn]; exact lowDigits_zero b
  have h2 : LowDigits b (n / b ^ l + 1) := by
    rw [Nat.div_eq_of_lt hn, zero_add]
    have hb2 : 2 ≤ b := by omega
    rw [lowDigits_iff_digitAt hb2]
    intro i; unfold digitAt
    rcases i with _ | i
    · simp only [pow_zero, Nat.div_one]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hgt : 1 < b ^ (i + 1) := by
        calc 1 < b := by omega
          _ = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt hgt, Nat.zero_mod]; omega
  rw [boxCount_eq_of_double_good hb3 hbodd l n h1 h2, Nat.cast_pow, div_pow]

/-- Exact bottom-scale bridge: summing `boxDensity 5 0 n * boxDensity 7 0 n` over
`n ∈ LowDigitsSet 3 K` gives `(SolSet K).card`. -/
theorem solSet_card_eq_sum_lowDigitsSet (K : ℕ) :
    ((SolSet K).card : ℝ) = ∑ n ∈ LowDigitsSet 3 K, boxDensity 5 0 n * boxDensity 7 0 n := by
  classical
  have hsub : SolSet K = (LowDigitsSet 3 K).filter (fun n => LowDigits 5 n ∧ LowDigits 7 n) := by
    ext n
    simp only [SolSet, LowDigitsSet, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [hsub, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [boxDensity_zero]
  by_cases h5 : LowDigits 5 n <;> by_cases h7 : LowDigits 7 n <;> simp [h5, h7]

/-- Exact top-scale identity: when `3^K ≤ 5^L` and `3^K ≤ 7^M`, summing
`boxDensity 5 L n * boxDensity 7 M n` over `n ∈ LowDigitsSet 3 K` gives
`2^K * (3 / 5)^L * (4 / 7)^M`. -/
theorem top_scale_sum_eq (K L M : ℕ) (hL : 3 ^ K ≤ 5 ^ L) (hM : 3 ^ K ≤ 7 ^ M) :
    ∑ n ∈ LowDigitsSet 3 K, boxDensity 5 L n * boxDensity 7 M n =
      (2 : ℝ) ^ K * (3 / 5 : ℝ) ^ L * (4 / 7 : ℝ) ^ M := by
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  have h3_3 : (3 : ℕ) ≤ 3 := by decide
  have h3_odd : Odd 3 := by decide
  have hcongr : ∀ n ∈ LowDigitsSet 3 K,
      boxDensity 5 L n * boxDensity 7 M n = (3 / 5 : ℝ) ^ L * (4 / 7 : ℝ) ^ M := by
    intro n hn
    rw [mem_lowDigitsSet] at hn
    have hn5 : n < 5 ^ L := lt_of_lt_of_le hn.1 hL
    have hn7 : n < 7 ^ M := lt_of_lt_of_le hn.1 hM
    rw [boxDensity_eq_of_lt_pow h5_3 h5_odd hn5, boxDensity_eq_of_lt_pow h7_3 h7_odd hn7]
    norm_num
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_lowDigitsSet h3_3 h3_odd K]
  norm_num
  ring

/-- Concrete resonance period `(35, 24, 20)` where `3^35 ≤ 5^24`, `3^35 ≤ 7^20`, and
`2^35 * (3/5)^24 * (4/7)^20 ≥ 2`. -/
theorem period_scale_bounds (m : ℕ) :
    3 ^ (35 * m) ≤ 5 ^ (24 * m) ∧
    3 ^ (35 * m) ≤ 7 ^ (20 * m) ∧
    (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (35 * m) * (3 / 5 : ℝ) ^ (24 * m) * (4 / 7 : ℝ) ^ (20 * m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) m
  · rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) m
  · rw [pow_mul, pow_mul, pow_mul]
    have hbase : (2 : ℝ) ≤ ((2 : ℝ) ^ 35) * ((3 / 5 : ℝ) ^ 24) * ((4 / 7 : ℝ) ^ 20) := by
      norm_num
    calc (2 : ℝ) ^ m
        ≤ (((2 : ℝ) ^ 35) * ((3 / 5 : ℝ) ^ 24) * ((4 / 7 : ℝ) ^ 20)) ^ m :=
           pow_le_pow_left₀ (by norm_num) hbase m
      _ = ((2 : ℝ) ^ 35) ^ m * ((3 / 5 : ℝ) ^ 24) ^ m * ((4 / 7 : ℝ) ^ 20) ^ m := by
           rw [mul_pow, mul_pow]

/-- Elementary exponential growth: `(C : ℝ) < (2 / 3) * 2 ^ (C + 2)` for all `C : ℕ`. -/
theorem nat_lt_two_thirds_mul_two_pow (C : ℕ) :
    (C : ℝ) < (2 / 3 : ℝ) * (2 : ℝ) ^ (C + 2) := by
  induction C with
  | zero => norm_num
  | succ n ih =>
    push_cast
    have hpow : (2 : ℝ) ^ (n + 1 + 2) = 2 * (2 : ℝ) ^ (n + 2) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ']
    have hge : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

/-- Reduction of `SolSet` unboundedness to the period cascade bound. -/
theorem solSet_unbounded_of_period_cascade
    (hcascade : ∀ m : ℕ,
      (2 / 3 : ℝ) * (∑ n ∈ LowDigitsSet 3 (35 * m),
        boxDensity 5 (24 * m) n * boxDensity 7 (20 * m) n) ≤
      ∑ n ∈ LowDigitsSet 3 (35 * m), boxDensity 5 0 n * boxDensity 7 0 n) :
    ∀ C : ℕ, ∃ K : ℕ, C < (SolSet K).card := by
  intro C
  refine ⟨35 * (C + 2), ?_⟩
  have hbounds := period_scale_bounds (C + 2)
  have htop := top_scale_sum_eq (35 * (C + 2)) (24 * (C + 2)) (20 * (C + 2))
    hbounds.1 hbounds.2.1
  have hbot := solSet_card_eq_sum_lowDigitsSet (35 * (C + 2))
  have hcas := hcascade (C + 2)
  have hlt := nat_lt_two_thirds_mul_two_pow C
  have hreal : (C : ℝ) < ((SolSet (35 * (C + 2))).card : ℝ) := by
    calc (C : ℝ)
        < (2 / 3 : ℝ) * (2 : ℝ) ^ (C + 2) := hlt
      _ ≤ (2 / 3 : ℝ) * ((2 : ℝ) ^ (35 * (C + 2)) *
            (3 / 5 : ℝ) ^ (24 * (C + 2)) * (4 / 7 : ℝ) ^ (20 * (C + 2))) := by
          linarith [hbounds.2.2]
      _ = (2 / 3 : ℝ) * (∑ n ∈ LowDigitsSet 3 (35 * (C + 2)),
            boxDensity 5 (24 * (C + 2)) n * boxDensity 7 (20 * (C + 2)) n) := by
          rw [htop]
      _ ≤ ∑ n ∈ LowDigitsSet 3 (35 * (C + 2)), boxDensity 5 0 n * boxDensity 7 0 n := hcas
      _ = ((SolSet (35 * (C + 2))).card : ℝ) := hbot.symm
  exact_mod_cast hreal

/-! ## Pointwise Carry-Free Cylinder Density (`cylDensity`) and Log-Free Schedule -/

/-- Full-cylinder density at scale `l` in base `b`:
`cylDensity b l n = (((b + 1) / 2) / b)^l * 1_{LowDigits b (n / b^l)}`. -/
noncomputable def cylDensity (b l n : ℕ) : ℝ :=
  haveI : DecidablePred (LowDigits b) := Classical.decPred _
  ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l * (if LowDigits b (n / b ^ l) then 1 else 0)

open Classical in
@[simp]
theorem cylDensity_zero (b n : ℕ) :
    cylDensity b 0 n = boxDensity b 0 n := by
  simp [cylDensity, boxDensity]

theorem cylDensity_nonneg (b l n : ℕ) : 0 ≤ cylDensity b l n := by
  unfold cylDensity
  positivity

/-- Top-scale identity for `cylDensity`: for `n < b^l`, `cylDensity b l n = (((b+1)/2) / b)^l`. -/
theorem cylDensity_eq_of_lt_pow {b l n : ℕ} (hn : n < b ^ l) :
    cylDensity b l n = ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l := by
  unfold cylDensity
  rw [Nat.div_eq_of_lt hn, if_pos (lowDigits_zero b), mul_one]

open Classical in
/-- Exact pointwise carry-free factorization of `cylDensity`: for all `l0 ≤ l1` and all `n : ℕ`,
`cylDensity b l0 n` factors into `cylDensity b l1 n` times a strictly `b^l1`-periodic function. -/
theorem cylDensity_split {b : ℕ} (hb2 : 2 ≤ b) {l0 l1 : ℕ} (hl : l0 ≤ l1) (n : ℕ) :
    cylDensity b l0 n =
      cylDensity b l1 n * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
        (if (n / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then 1 else 0) := by
  unfold cylDensity
  have hdiv : n / b ^ l0 / b ^ (l1 - l0) = n / b ^ l1 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hl]
  have hmod_lt : n / b ^ l0 % b ^ (l1 - l0) < b ^ (l1 - l0) :=
    Nat.mod_lt _ (pow_pos (by omega) _)
  have hiff : LowDigits b (n / b ^ l0) ↔
      (n / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) ∧ LowDigits b (n / b ^ l1) := by
    rw [lowDigits_mod_and_div_iff hb2 (l1 - l0) (n / b ^ l0), hdiv, mem_lowDigitsSet]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hmod_lt, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hr_ne : (((b + 1) / 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (b + 1) / 2 := by omega
    positivity
  have hpow : ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l0 =
      ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l1 *
        ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) := by
    have hl1 : l1 = l0 + (l1 - l0) := (Nat.add_sub_of_le hl).symm
    conv_rhs => lhs; rw [hl1, pow_add]
    rw [mul_assoc]
    suffices h1 : ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ (l1 - l0) *
        ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) = 1 by
      rw [h1, mul_one]
    rw [← mul_pow, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hb_ne hr_ne), one_pow]
  by_cases hlow : LowDigits b (n / b ^ l0)
  · obtain ⟨hm, hd⟩ := hiff.mp hlow
    rw [if_pos hlow, if_pos hd, if_pos hm]
    linarith [hpow]
  · rw [if_neg hlow, mul_zero]
    by_cases hd : LowDigits b (n / b ^ l1)
    · have hm : (n / b ^ l0) % b ^ (l1 - l0) ∉ LowDigitsSet b (l1 - l0) :=
        fun hm => hlow (hiff.mpr ⟨hm, hd⟩)
      rw [if_neg hm, mul_zero]
    · rw [if_neg hd, mul_zero, zero_mul, zero_mul]

/-- Log-free integer scale schedule for base 5 and base 7 relative to base-3 scale `k`. -/
def lScale (k : ℕ) : ℕ := (24 * k + 34) / 35
def mScale (k : ℕ) : ℕ := (20 * k + 34) / 35

@[simp] theorem lScale_zero : lScale 0 = 0 := rfl
@[simp] theorem mScale_zero : mScale 0 = 0 := rfl

theorem lScale_period (m : ℕ) : lScale (35 * m) = 24 * m := by unfold lScale; omega
theorem mScale_period (m : ℕ) : mScale (35 * m) = 20 * m := by unfold mScale; omega

theorem lScale_mono {k1 k2 : ℕ} (h : k1 ≤ k2) : lScale k1 ≤ lScale k2 := by unfold lScale; omega
theorem mScale_mono {k1 k2 : ℕ} (h : k1 ≤ k2) : mScale k1 ≤ mScale k2 := by unfold mScale; omega

/-- Period-stepped cylinder cascade sum on `LowDigitsSet 3 (35 * m)`. -/
noncomputable def periodCascadeSum (m s : ℕ) : ℝ :=
  ∑ n ∈ LowDigitsSet 3 (35 * m),
    cylDensity 5 (24 * s) n * cylDensity 7 (20 * s) n

theorem periodCascadeSum_zero (m : ℕ) :
    periodCascadeSum m 0 =
      ∑ n ∈ LowDigitsSet 3 (35 * m), boxDensity 5 0 n * boxDensity 7 0 n := by
  simp [periodCascadeSum, cylDensity_zero]

theorem periodCascadeSum_nonneg (m s : ℕ) : 0 ≤ periodCascadeSum m s := by
  unfold periodCascadeSum
  exact Finset.sum_nonneg fun n _ => mul_nonneg (cylDensity_nonneg _ _ _) (cylDensity_nonneg _ _ _)

theorem periodCascadeSum_top (m : ℕ) :
    periodCascadeSum m m =
      ∑ n ∈ LowDigitsSet 3 (35 * m), boxDensity 5 (24 * m) n * boxDensity 7 (20 * m) n := by
  unfold periodCascadeSum
  have hbounds := period_scale_bounds m
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  apply Finset.sum_congr rfl
  intro n hn
  rw [mem_lowDigitsSet] at hn
  have hn5 : n < 5 ^ (24 * m) := lt_of_lt_of_le hn.1 hbounds.1
  have hn7 : n < 7 ^ (20 * m) := lt_of_lt_of_le hn.1 hbounds.2.1
  rw [cylDensity_eq_of_lt_pow hn5, cylDensity_eq_of_lt_pow hn7,
      boxDensity_eq_of_lt_pow h5_3 h5_odd hn5, boxDensity_eq_of_lt_pow h7_3 h7_odd hn7]

open Classical in
/-- Exact pointwise step identity for `periodCascadeSum`: the difference between scale `s + 1`
and scale `s` factors out `cylDensity 5 (24 * (s + 1)) n * cylDensity 7 (20 * (s + 1)) n`. -/
theorem periodCascade_term_diff (s n : ℕ) :
    cylDensity 5 (24 * (s + 1)) n * cylDensity 7 (20 * (s + 1)) n -
      cylDensity 5 (24 * s) n * cylDensity 7 (20 * s) n =
    cylDensity 5 (24 * (s + 1)) n * cylDensity 7 (20 * (s + 1)) n *
      (1 - ((5 : ℝ) / 3) ^ 24 * ((7 : ℝ) / 4) ^ 20 *
        (if (n / 5 ^ (24 * s)) % 5 ^ 24 ∈ LowDigitsSet 5 24 then 1 else 0) *
        (if (n / 7 ^ (20 * s)) % 7 ^ 20 ∈ LowDigitsSet 7 20 then 1 else 0)) := by
  have h5 := cylDensity_split (by decide : 2 ≤ 5) (by omega : 24 * s ≤ 24 * (s + 1)) n
  have h7 := cylDensity_split (by decide : 2 ≤ 7) (by omega : 20 * s ≤ 20 * (s + 1)) n
  have hsub5 : 24 * (s + 1) - 24 * s = 24 := by omega
  have hsub7 : 20 * (s + 1) - 20 * s = 20 := by omega
  have hr5 : (((5 + 1) / 2 : ℕ) : ℝ) = 3 := by norm_num
  have hr7 : (((7 + 1) / 2 : ℕ) : ℝ) = 4 := by norm_num
  rw [hsub5, hr5] at h5
  rw [hsub7, hr7] at h7
  rw [h5, h7]
  ring

open Classical in
/-- Shifted carry-free factorization of `cylDensity`: whenever `2 * Smax + b ^ l0 ≤ b ^ l1`,
for every `n : ℕ` and every `s ≤ Smax`, `cylDensity b l0 (n + s)` factors out the `s`-independent
coarse density `cylDensity b l1 (n + Smax)`. -/
theorem cylDensity_split_shift {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 : ℕ} (hl : l0 ≤ l1) {Smax : ℕ} (hS : 2 * Smax + b ^ l0 ≤ b ^ l1)
    (n : ℕ) {s : ℕ} (hs : s ≤ Smax) :
    cylDensity b l0 (n + s) =
      cylDensity b l1 (n + Smax) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
        (if ((n + s) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then 1 else 0) := by
  rw [cylDensity_split (by omega) hl (n + s)]
  by_cases hdiv : (n + s) / b ^ l1 = (n + Smax) / b ^ l1
  · unfold cylDensity
    rw [hdiv]
  · have hnot : ((n + s) / b ^ l0) % b ^ (l1 - l0) ∉ LowDigitsSet b (l1 - l0) := by
      intro hmem
      rw [mem_lowDigitsSet] at hmem
      have hhalf := lowDigits_le_half_pow hb3 hbodd (l1 - l0) _ hmem.1 hmem.2
      have hle_div : (n + s) / b ^ l1 < (n + Smax) / b ^ l1 := by
        have : (n + s) / b ^ l1 ≤ (n + Smax) / b ^ l1 :=
          Nat.div_le_div_right (by omega)
        omega
      have hmul : ((n + s) / b ^ l1 + 1) * b ^ l1 ≤ n + Smax := by
        have hpos : 0 < b ^ l1 := pow_pos (by omega) l1
        exact (Nat.le_div_iff_mul_le hpos).mp hle_div
      have hmod_ge : b ^ l1 + s ≤ (n + s) % b ^ l1 + Smax := by
        have := Nat.div_add_mod (n + s) (b ^ l1)
        nlinarith
      have hpow : b ^ l1 = b ^ l0 * b ^ (l1 - l0) := by
        rw [← pow_add, Nat.add_sub_of_le hl]
      have hq : ((n + s) / b ^ l0) % b ^ (l1 - l0) = ((n + s) % b ^ l1) / b ^ l0 := by
        rw [hpow, Nat.mod_mul_right_div_self]
      have hrem : (n + s) % b ^ l1 < b ^ l0 * (((n + s) / b ^ l0) % b ^ (l1 - l0) + 1) := by
        rw [hq]
        have hpos0 : 0 < b ^ l0 := pow_pos (by omega) l0
        have := Nat.div_add_mod ((n + s) % b ^ l1) (b ^ l0)
        have := Nat.mod_lt ((n + s) % b ^ l1) hpos0
        linarith
      have hhalf0 : b ^ l0 * (2 * (((n + s) / b ^ l0) % b ^ (l1 - l0)) + 1) ≤ b ^ l1 := by
        rw [hpow]
        exact Nat.mul_le_mul_left (b ^ l0) hhalf
      nlinarith
    rw [if_neg hnot, mul_zero, mul_zero]

/-! ## Constant-`δ` Lookahead Bootstrap and `fejerDensity` -/

/-- **Constant-`δ` Lookahead Bootstrap**:
If `c ∈ (0, 1]`, `0 ≤ δ ≤ (1 - c) * c`, `0 ≤ S j` for all `j ≤ m`, and `S : ℕ → ℝ` satisfies
`S (s + 1) - S s ≤ δ * S (min (s + 2) m)` for all `s < m`,
then `c * S (s + 1) ≤ S s` for all `s < m`, and consequently `c ^ m * S m ≤ S 0`. -/
theorem cascade_bootstrap_const_lookahead (m : ℕ) (S : ℕ → ℝ) (c δ : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hδc : δ ≤ (1 - c) * c)
    (hnonneg : ∀ j, j ≤ m → 0 ≤ S j)
    (hstep : ∀ s, s < m → S (s + 1) - S s ≤ δ * S (min (s + 2) m)) :
    (∀ s, s < m → c * S (s + 1) ≤ S s) ∧ c ^ m * S m ≤ S 0 := by
  have hrec : ∀ k, k ≤ m → ∀ s, s = m - k → s < m → c * S (s + 1) ≤ S s := by
    intro k
    induction k with
    | zero =>
      intro _ s hs hlt
      omega
    | succ k ih =>
      intro hkm s hs hlt
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hsm : s + 1 = m := by omega
        have hmin : min (s + 2) m = m := by omega
        have hst := hstep s hlt
        rw [hmin, ← hsm] at hst
        have hSm : 0 ≤ S (s + 1) := hnonneg (s + 1) (by omega)
        have hδ1 : δ ≤ 1 - c := by nlinarith
        have hmul : δ * S (s + 1) ≤ (1 - c) * S (s + 1) :=
          mul_le_mul_of_nonneg_right hδ1 hSm
        linarith
      · have hih := ih (by omega) (s + 1) (by omega) (by omega)
        have hmin : min (s + 2) m = s + 2 := by omega
        have hst := hstep s hlt
        rw [hmin] at hst
        have hS2 : 0 ≤ S (s + 2) := hnonneg (s + 2) (by omega)
        have hmul1 : δ * S (s + 2) ≤ (1 - c) * (c * S (s + 2)) := by
          have : δ ≤ (1 - c) * c := hδc
          have h := mul_le_mul_of_nonneg_right this hS2
          linarith
        have hmul2 : (1 - c) * (c * S (s + 2)) ≤ (1 - c) * S (s + 1) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
        linarith
  have hall : ∀ s, s < m → c * S (s + 1) ≤ S s := by
    intro s hlt
    exact hrec (m - s) (by omega) s (by omega) hlt
  refine ⟨hall, ?_⟩
  have hpow : ∀ j, j ≤ m → c ^ j * S j ≤ S 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ihj =>
      intro hjm
      have h1 := ihj (by omega)
      have h2 := hall j (by omega)
      have hcj : 0 ≤ c ^ j := pow_nonneg (le_of_lt hc0) j
      calc c ^ (j + 1) * S (j + 1)
          = c ^ j * (c * S (j + 1)) := by rw [pow_succ]; ring
        _ ≤ c ^ j * S j := mul_le_mul_of_nonneg_left h2 hcj
        _ ≤ S 0 := h1
  exact hpow m (le_refl m)

/-- 1D block-averaged Fejér cylinder density at scale `l` in base `b`:
`fejerDensity b l n = (1 / b^l) * ∑ r ∈ Finset.range (b^l), cylDensity b l (n + r)`. -/
noncomputable def fejerDensity (b l n : ℕ) : ℝ :=
  (1 / (b : ℝ) ^ l) * ∑ r ∈ Finset.range (b ^ l), cylDensity b l (n + r)

@[simp]
theorem fejerDensity_zero (b n : ℕ) :
    fejerDensity b 0 n = boxDensity b 0 n := by
  simp only [fejerDensity, pow_zero, Finset.range_one, Finset.sum_singleton, add_zero,
    cylDensity_zero, div_one, one_mul]

theorem fejerDensity_nonneg (b l n : ℕ) : 0 ≤ fejerDensity b l n := by
  unfold fejerDensity
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => cylDensity_nonneg b l (n + r))

/-- Top-scale identity for `fejerDensity`: for odd `b ≥ 3` and `n < b^l`,
`fejerDensity b l n = (((b + 1) / 2) / b)^l`. -/
theorem fejerDensity_eq_of_lt_pow {b : ℕ} (hb3 : 3 ≤ b) {l n : ℕ} (hn : n < b ^ l) :
    fejerDensity b l n = ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l := by
  unfold fejerDensity
  have hcongr : ∀ r ∈ Finset.range (b ^ l),
      cylDensity b l (n + r) = ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold cylDensity
    have hlow : LowDigits b ((n + r) / b ^ l) := by
      have hdiv_le : (n + r) / b ^ l ≤ 1 := by
        have hpos : 0 < b ^ l := pow_pos (by omega) l
        have hlt2 : (n + r) / b ^ l < 2 :=
          (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiv_le with h0 | h1
      · rw [h0]; exact lowDigits_zero b
      · rw [h1]
        rw [lowDigits_iff_digitAt (by omega)]
        intro i; unfold digitAt
        rcases i with _ | i
        · simp only [pow_zero, Nat.div_one]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · have hgt : 1 < b ^ (i + 1) := by
            calc 1 < b := by omega
              _ = b ^ 1 := (pow_one b).symm
              _ ≤ b ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.div_eq_of_lt hgt, Nat.zero_mod]
          omega
    rw [if_pos hlow, mul_one]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hb_ne : (b : ℝ) ^ l ≠ 0 := by positivity
  rw [Nat.cast_pow]
  field_simp

open Classical in
/-- Shifted carry-free factorization of `fejerDensity`: corollary of `cylDensity_split_shift`. -/
theorem fejerDensity_split_shift {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 : ℕ} (hl : l0 ≤ l1) {Smax : ℕ} (hS : 2 * Smax + b ^ l0 ≤ b ^ l1)
    (n : ℕ) {s : ℕ} (hs : s + b ^ l0 ≤ Smax + 1) :
    fejerDensity b l0 (n + s) =
      cylDensity b l1 (n + Smax) *
        ((1 / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
          ∑ r ∈ Finset.range (b ^ l0),
            if ((n + s + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then 1 else 0) := by
  unfold fejerDensity
  have hcongr : ∀ r ∈ Finset.range (b ^ l0),
      cylDensity b l0 (n + s + r) =
        cylDensity b l1 (n + Smax) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
          (if ((n + s + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then 1 else 0) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hsr : s + r ≤ Smax := by omega
    have hadd : n + s + r = n + (s + r) := by omega
    rw [hadd, cylDensity_split_shift hb3 hbodd hl hS n hsr]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  ring

/-- **Pointwise Absorption of `cylDensity` into `fejerDensity`**:
For any odd `b ≥ 5`, `l : ℕ`, `n0 u Smax : ℕ` with `u ≤ Smax` and `Smax < b ^ l`,
every shift `r ∈ [b^l, ((b - 1) / 2) * b^l)` aligns `(n0 + u + r) / b^(l + 1)` with
`(n0 + Smax) / b^(l + 1)`, yielding
`cylDensity b l (n0 + Smax) ≤ (2 * b^2 / (((b - 3) / 2) * ((b + 1) / 2))) * fejerDensity b (l + 1) (n0 + u)`. -/
theorem cylDensity_le_fejerDensity_succ {b : ℕ} (hb5 : 5 ≤ b) (hbodd : Odd b)
    (l n0 : ℕ) {u Smax : ℕ} (hu : u ≤ Smax) (hS : Smax < b ^ l) :
    cylDensity b l (n0 + Smax) ≤
      ((b : ℝ) ^ 2 / (((((b - 1) / 2 - 1 : ℕ) : ℝ) * (((b + 1) / 2 : ℕ) : ℝ)))) *
        fejerDensity b (l + 1) (n0 + u) := by
  classical
  by_cases hlow : LowDigits b ((n0 + Smax) / b ^ l)
  · have hb2 : 2 ≤ b := by omega
    have hpos_l : 0 < b ^ l := pow_pos (by omega) l
    have hpos_l1 : 0 < b ^ (l + 1) := pow_pos (by omega) (l + 1)
    have hsplit := (lowDigits_mod_and_div_iff hb2 1 ((n0 + Smax) / b ^ l)).mp hlow
    rw [pow_one, Nat.div_div_eq_div_mul, ← pow_succ] at hsplit
    have hdig : ((n0 + Smax) / b ^ l) % b ≤ (b - 1) / 2 := by
      have hd0 := (lowDigits_iff_digitAt hb2).mp hsplit.1 0
      have hlt_b : ((n0 + Smax) / b ^ l) % b < b := Nat.mod_lt _ (by omega)
      simpa [digitAt, Nat.mod_eq_of_lt hlt_b] using hd0
    have hB2 : 2 * ((b - 1) / 2) + 1 = b := by
      obtain ⟨c, rfl⟩ := hbodd; omega
    have hm_ge : 2 ≤ (b - 1) / 2 := by omega
    set Q := (n0 + Smax) / b ^ (l + 1)
    have hQ_low : LowDigits b Q := hsplit.2
    have hy_lt : n0 + Smax < Q * b ^ (l + 1) + ((b - 1) / 2 + 1) * b ^ l := by
      have hdiv_mod := Nat.div_add_mod ((n0 + Smax) / b ^ l) b
      have h1 : (n0 + Smax) / b ^ l / b = Q := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      rw [h1] at hdiv_mod
      have h2 : (n0 + Smax) / b ^ l < Q * b + ((b - 1) / 2 + 1) := by linarith
      have h3 := Nat.div_add_mod (n0 + Smax) (b ^ l)
      have h4 := Nat.mod_lt (n0 + Smax) hpos_l
      have h5 : ((n0 + Smax) / b ^ l + 1) * b ^ l ≤ (Q * b + ((b - 1) / 2 + 1)) * b ^ l :=
        Nat.mul_le_mul_right (b ^ l) h2
      have h6 : Q * b * b ^ l = Q * b ^ (l + 1) := by rw [pow_succ]; ring
      nlinarith
    have hy_ge : Q * b ^ (l + 1) ≤ n0 + Smax := Nat.div_mul_le_self (n0 + Smax) (b ^ (l + 1))
    set I := Finset.Ico (b ^ l) (((b - 1) / 2) * b ^ l)
    have hI_sub : I ⊆ Finset.range (b ^ (l + 1)) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      rw [Finset.mem_range, pow_succ']
      have hle_b : (b - 1) / 2 ≤ b := by omega
      have := Nat.mul_le_mul_right (b ^ l) hle_b
      omega
    have hI_eq : ∀ r ∈ I, cylDensity b (l + 1) (n0 + u + r) =
        ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ (l + 1) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hdiv_eq : (n0 + u + r) / b ^ (l + 1) = Q := by
        apply Nat.div_eq_of_lt_le
        · linarith
        · have hsum_b : ((b - 1) / 2 + 1) * b ^ l + ((b - 1) / 2) * b ^ l = b ^ (l + 1) := by
            rw [pow_succ']
            calc ((b - 1) / 2 + 1) * b ^ l + ((b - 1) / 2) * b ^ l
                = (2 * ((b - 1) / 2) + 1) * b ^ l := by ring
              _ = b * b ^ l := by rw [hB2]
          linarith
      unfold cylDensity
      rw [hdiv_eq, if_pos hQ_low, mul_one]
    have hsum_ge :
        ((I.card : ℕ) : ℝ) * ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ (l + 1) ≤
          ∑ r ∈ Finset.range (b ^ (l + 1)), cylDensity b (l + 1) (n0 + u + r) := by
      calc ((I.card : ℕ) : ℝ) * ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ (l + 1)
          = ∑ r ∈ I, cylDensity b (l + 1) (n0 + u + r) := by
            rw [Finset.sum_congr rfl hI_eq, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.range (b ^ (l + 1)), cylDensity b (l + 1) (n0 + u + r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun r _ _ => cylDensity_nonneg _ _ _)
    have hcard : I.card = ((b - 1) / 2 - 1) * b ^ l := by
      simp only [I, Nat.card_Ico]
      calc ((b - 1) / 2) * b ^ l - b ^ l
          = ((b - 1) / 2) * b ^ l - 1 * b ^ l := by rw [one_mul]
        _ = ((b - 1) / 2 - 1) * b ^ l := (Nat.sub_mul ((b - 1) / 2) 1 (b ^ l)).symm
    have hcyl_val : cylDensity b l (n0 + Smax) = ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l := by
      unfold cylDensity
      rw [if_pos hlow, mul_one]
    unfold fejerDensity
    rw [hcyl_val]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have hr_pos : (0 : ℝ) < (((b + 1) / 2 : ℕ) : ℝ) := by
      have : 0 < (b + 1) / 2 := by omega
      positivity
    have hm1_pos : (0 : ℝ) < (((b - 1) / 2 - 1 : ℕ) : ℝ) := by
      have : 0 < (b - 1) / 2 - 1 := by omega
      positivity
    have hcoeff_nonneg : (0 : ℝ) ≤
        ((b : ℝ) ^ 2 / (((((b - 1) / 2 - 1 : ℕ) : ℝ) * (((b + 1) / 2 : ℕ) : ℝ)))) *
          (1 / (b : ℝ) ^ (l + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hcoeff_nonneg
    have hlhs :
        ((b : ℝ) ^ 2 / (((((b - 1) / 2 - 1 : ℕ) : ℝ) * (((b + 1) / 2 : ℕ) : ℝ)))) *
          (1 / (b : ℝ) ^ (l + 1)) *
          (((I.card : ℕ) : ℝ) * ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ (l + 1)) =
        ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ^ l := by
      rw [hcard, Nat.cast_mul, Nat.cast_pow, pow_succ ((b : ℝ)) l,
        pow_succ ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) l]
      field_simp
    linarith
  · have h0 : cylDensity b l (n0 + Smax) = 0 := by
      unfold cylDensity
      rw [if_neg hlow, mul_zero]
    rw [h0]
    have hfejer := fejerDensity_nonneg b (l + 1) (n0 + u)
    positivity

/-- Period-stepped Fejér cascade sum on `LowDigitsSet 3 (35 * m)`. -/
noncomputable def fejerCascadeSum (m s : ℕ) : ℝ :=
  ∑ n ∈ LowDigitsSet 3 (35 * m),
    fejerDensity 5 (24 * s) n * fejerDensity 7 (20 * s) n

theorem fejerCascadeSum_zero (m : ℕ) :
    fejerCascadeSum m 0 =
      ∑ n ∈ LowDigitsSet 3 (35 * m), boxDensity 5 0 n * boxDensity 7 0 n := by
  simp [fejerCascadeSum, fejerDensity_zero]

theorem fejerCascadeSum_nonneg (m s : ℕ) : 0 ≤ fejerCascadeSum m s := by
  unfold fejerCascadeSum
  exact Finset.sum_nonneg fun n _ => mul_nonneg (fejerDensity_nonneg _ _ _) (fejerDensity_nonneg _ _ _)

theorem fejerCascadeSum_top (m : ℕ) :
    fejerCascadeSum m m =
      ∑ n ∈ LowDigitsSet 3 (35 * m), boxDensity 5 (24 * m) n * boxDensity 7 (20 * m) n := by
  unfold fejerCascadeSum
  have hbounds := period_scale_bounds m
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  apply Finset.sum_congr rfl
  intro n hn
  rw [mem_lowDigitsSet] at hn
  have hn5 : n < 5 ^ (24 * m) := lt_of_lt_of_le hn.1 hbounds.1
  have hn7 : n < 7 ^ (20 * m) := lt_of_lt_of_le hn.1 hbounds.2.1
  rw [fejerDensity_eq_of_lt_pow h5_3 hn5, fejerDensity_eq_of_lt_pow h7_3 hn7,
      boxDensity_eq_of_lt_pow h5_3 h5_odd hn5, boxDensity_eq_of_lt_pow h7_3 h7_odd hn7]

theorem nat_lt_four_thirds_pow (C : ℕ) :
    (C : ℝ) < (4 / 3 : ℝ) ^ (3 * C + 3) := by
  induction C with
  | zero => norm_num
  | succ n ih =>
    push_cast
    have hstep : 3 * (n + 1) + 3 = (3 * n + 3) + 3 := by omega
    rw [hstep, pow_add]
    have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (3 * n + 3) :=
      one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 := by norm_num
    nlinarith

/-- Reduction of `SolSet` unboundedness to the constant-`δ` lookahead step bound for `fejerCascadeSum`. -/
theorem solSet_unbounded_of_fejer_step
    (hstep : ∀ m s : ℕ, s < m →
      fejerCascadeSum m (s + 1) - fejerCascadeSum m s ≤
        (2 / 9 : ℝ) * fejerCascadeSum m (min (s + 2) m)) :
    ∀ C : ℕ, ∃ K : ℕ, C < (SolSet K).card := by
  intro C
  set m := 3 * C + 3
  refine ⟨35 * m, ?_⟩
  have hboot := (cascade_bootstrap_const_lookahead m (fejerCascadeSum m) (2 / 3) (2 / 9)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j _ => fejerCascadeSum_nonneg m j) (hstep m)).2
  have hbounds := period_scale_bounds m
  have htop := top_scale_sum_eq (35 * m) (24 * m) (20 * m) hbounds.1 hbounds.2.1
  rw [fejerCascadeSum_top, htop, fejerCascadeSum_zero, ← solSet_card_eq_sum_lowDigitsSet] at hboot
  have hpow : (4 / 3 : ℝ) ^ m = (2 / 3 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  have h2m : (2 / 3 : ℝ) ^ m * (2 : ℝ) ^ m ≤
      (2 / 3 : ℝ) ^ m * ((2 : ℝ) ^ (35 * m) * (3 / 5 : ℝ) ^ (24 * m) * (4 / 7 : ℝ) ^ (20 * m)) :=
    mul_le_mul_of_nonneg_left hbounds.2.2 (by positivity)
  have hlt := nat_lt_four_thirds_pow C
  have hreal : (C : ℝ) < ((SolSet (35 * m)).card : ℝ) := by linarith
  exact_mod_cast hreal

/-- Multi-digit block decomposition of a sum over `LowDigitsSet 3 (k1 + k2)`. -/
theorem sum_lowDigitsSet_three_add (k1 k2 : ℕ) :
    ∀ f : ℕ → ℝ, (∑ n ∈ LowDigitsSet 3 (k1 + k2), f n) =
      ∑ q ∈ LowDigitsSet 3 k2, ∑ u ∈ LowDigitsSet 3 k1, f (q * 3 ^ k1 + u) := by
  induction k2 with
  | zero =>
    intro f
    have hset : LowDigitsSet 3 0 = {0} := by
      ext n
      rw [mem_lowDigitsSet, pow_zero, Finset.mem_singleton]
      exact ⟨fun ⟨hn, _⟩ => by omega, fun h => by subst h; exact ⟨by omega, lowDigits_zero 3⟩⟩
    simp [hset]
  | succ k2 ih =>
    intro f
    rw [← Nat.add_assoc, sum_lowDigitsSet_three_succ (k1 + k2) f, Finset.sum_add_distrib,
      ih f, ih (fun x => f (x + 3 ^ (k1 + k2))), sum_lowDigitsSet_three_succ k2,
      Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro u _
    have heq : q * 3 ^ k1 + u + 3 ^ (k1 + k2) = (q + 3 ^ k2) * 3 ^ k1 + u := by
      rw [pow_add]
      ring
    rw [heq]

open Classical in
/-- Local periodic factor in `fejerDensity_split_shift`. -/
noncomputable def fejerLocalFactor (b l0 l1 x : ℕ) : ℝ :=
  (1 / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
    ∑ r ∈ Finset.range (b ^ l0),
      if ((x + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then 1 else 0

theorem fejerDensity_split_shift_local {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {l0 l1 : ℕ} (hl : l0 ≤ l1) {Smax : ℕ} (hS : 2 * Smax + b ^ l0 ≤ b ^ l1)
    (n : ℕ) {s : ℕ} (hs : s + b ^ l0 ≤ Smax + 1) :
    fejerDensity b l0 (n + s) =
      cylDensity b l1 (n + Smax) * fejerLocalFactor b l0 l1 (n + s) :=
  fejerDensity_split_shift hb3 hbodd hl hS n hs

/-- Upper bound of `fejerDensity b l (n + s)` by `cylDensity b (l + 1) (n + Smax)`
as an immediate corollary of `fejerDensity_split_shift`. -/
theorem fejerDensity_le_cylDensity_succ {b : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    (l : ℕ) {Smax : ℕ} (hS : 2 * Smax + b ^ l ≤ b ^ (l + 1))
    (n : ℕ) {s : ℕ} (hs : s + b ^ l ≤ Smax + 1) :
    fejerDensity b l (n + s) ≤
      ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) * cylDensity b (l + 1) (n + Smax) := by
  classical
  rw [fejerDensity_split_shift hb3 hbodd (Nat.le_succ l) hS n hs]
  have hsub : l + 1 - l = 1 := by omega
  rw [hsub, pow_one, pow_one]
  have hsum_le :
      (∑ r ∈ Finset.range (b ^ l),
        if ((n + s + r) / b ^ l) % b ∈ LowDigitsSet b 1 then (1 : ℝ) else 0) ≤
      (b : ℝ) ^ l := by
    calc (∑ r ∈ Finset.range (b ^ l),
          if ((n + s + r) / b ^ l) % b ∈ LowDigitsSet b 1 then (1 : ℝ) else 0)
        ≤ ∑ _r ∈ Finset.range (b ^ l), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro r _
          split_ifs <;> norm_num
      _ = (b : ℝ) ^ l := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hpos_b : (0 : ℝ) < (b : ℝ) ^ l := by positivity
  have hpos_r : (0 : ℝ) ≤ ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) := by positivity
  have hpos_cyl : 0 ≤ cylDensity b (l + 1) (n + Smax) := cylDensity_nonneg _ _ _
  have hfac_le :
      (1 / (b : ℝ) ^ l) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) *
        (∑ r ∈ Finset.range (b ^ l),
          if ((n + s + r) / b ^ l) % b ∈ LowDigitsSet b 1 then (1 : ℝ) else 0) ≤
      ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) := by
    calc (1 / (b : ℝ) ^ l) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) *
          (∑ r ∈ Finset.range (b ^ l),
            if ((n + s + r) / b ^ l) % b ∈ LowDigitsSet b 1 then (1 : ℝ) else 0)
        ≤ (1 / (b : ℝ) ^ l) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) * (b : ℝ) ^ l := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) := by
          field_simp
  calc cylDensity b (l + 1) (n + Smax) *
        ((1 / (b : ℝ) ^ l) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) *
          (∑ r ∈ Finset.range (b ^ l),
            if ((n + s + r) / b ^ l) % b ∈ LowDigitsSet b 1 then (1 : ℝ) else 0))
      ≤ cylDensity b (l + 1) (n + Smax) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac_le hpos_cyl
    _ = ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) * cylDensity b (l + 1) (n + Smax) :=
        mul_comm _ _

/-- One-step lower bound for 3-period blocks of `fejerCascadeSum` from a local factor lower bound. -/
theorem fejerCascadeSum_three_period_step (m s : ℕ) (hs : s < m)
    (hlocal : ∀ n0 : ℕ,
      (1 / 2 : ℝ) * (2 : ℝ) ^ (105 * (s + 1)) ≤
        ∑ u ∈ LowDigitsSet 3 (105 * (s + 1)),
          fejerLocalFactor 5 (72 * s) (72 * (s + 1) + 1) (n0 + u) *
            fejerLocalFactor 7 (60 * s) (60 * (s + 1) + 1) (n0 + u)) :
    (6 / 35 : ℝ) * fejerCascadeSum (3 * m) (3 * (s + 1)) ≤
      fejerCascadeSum (3 * m) (3 * s) := by
  obtain ⟨k1, hk1_def⟩ : ∃ k1, k1 = 105 * (s + 1) := ⟨_, rfl⟩
  obtain ⟨k2, hk2_def⟩ : ∃ k2, k2 = 105 * (m - (s + 1)) := ⟨_, rfl⟩
  have hk_add : k1 + k2 = 35 * (3 * m) := by omega
  obtain ⟨l0, hl0_def⟩ : ∃ l0, l0 = 72 * s := ⟨_, rfl⟩
  obtain ⟨m0, hm0_def⟩ : ∃ m0, m0 = 60 * s := ⟨_, rfl⟩
  obtain ⟨l1, hl1_def⟩ : ∃ l1, l1 = 72 * (s + 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1_def⟩ : ∃ m1, m1 = 60 * (s + 1) := ⟨_, rfl⟩
  rw [← hk1_def, ← hl0_def, ← hl1_def, ← hm0_def, ← hm1_def] at hlocal
  have hl0_eq : 24 * (3 * s) = l0 := by omega
  have hm0_eq : 20 * (3 * s) = m0 := by omega
  have hl1_eq : 24 * (3 * (s + 1)) = l1 := by omega
  have hm1_eq : 20 * (3 * (s + 1)) = m1 := by omega
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  have h3_3 : (3 : ℕ) ≤ 3 := by decide
  have h3_odd : Odd 3 := by decide
  have hb_s1 := period_scale_bounds (3 * (s + 1))
  have hk1_5 : 3 ^ k1 ≤ 5 ^ l1 := by
    have h1 : 35 * (3 * (s + 1)) = k1 := by omega
    rw [← h1, ← hl1_eq]
    exact hb_s1.1
  have hk1_7 : 3 ^ k1 ≤ 7 ^ m1 := by
    have h1 : 35 * (3 * (s + 1)) = k1 := by omega
    rw [← h1, ← hm1_eq]
    exact hb_s1.2.1
  obtain ⟨Smax5, hSmax5⟩ : ∃ Smax5, Smax5 = (3 ^ k1 - 1) / 2 + 5 ^ l1 := ⟨_, rfl⟩
  obtain ⟨Smax7, hSmax7⟩ : ∃ Smax7, Smax7 = (3 ^ k1 - 1) / 2 + 7 ^ m1 := ⟨_, rfl⟩
  have hS5_1 : 2 * Smax5 + 5 ^ l1 ≤ 5 ^ (l1 + 1) := by
    rw [pow_succ, hSmax5]
    omega
  have hS7_1 : 2 * Smax7 + 7 ^ m1 ≤ 7 ^ (m1 + 1) := by
    rw [pow_succ, hSmax7]
    omega
  have hl0_le_l1 : l0 ≤ l1 := by omega
  have hm0_le_m1 : m0 ≤ m1 := by omega
  have hpow5_le : 5 ^ l0 ≤ 5 ^ l1 := Nat.pow_le_pow_right (by decide) hl0_le_l1
  have hpow7_le : 7 ^ m0 ≤ 7 ^ m1 := Nat.pow_le_pow_right (by decide) hm0_le_m1
  have hS5_0 : 2 * Smax5 + 5 ^ l0 ≤ 5 ^ (l1 + 1) := by omega
  have hS7_0 : 2 * Smax7 + 7 ^ m0 ≤ 7 ^ (m1 + 1) := by omega
  set W : ℕ → ℝ := fun q =>
    cylDensity 5 (l1 + 1) (q * 3 ^ k1 + Smax5) *
      cylDensity 7 (m1 + 1) (q * 3 ^ k1 + Smax7)
  have hW_nonneg : ∀ q, 0 ≤ W q := fun q =>
    mul_nonneg (cylDensity_nonneg _ _ _) (cylDensity_nonneg _ _ _)
  have hu_bound : ∀ u ∈ LowDigitsSet 3 k1, u ≤ (3 ^ k1 - 1) / 2 := by
    intro u hu
    rw [mem_lowDigitsSet] at hu
    have hhalf := lowDigits_le_half_pow h3_3 h3_odd k1 u hu.1 hu.2
    omega
  have hsum_s : fejerCascadeSum (3 * m) (3 * s) =
      ∑ q ∈ LowDigitsSet 3 k2, W q *
        (∑ u ∈ LowDigitsSet 3 k1,
          fejerLocalFactor 5 l0 (l1 + 1) (q * 3 ^ k1 + u) *
            fejerLocalFactor 7 m0 (m1 + 1) (q * 3 ^ k1 + u)) := by
    unfold fejerCascadeSum
    rw [← hk_add, hl0_eq, hm0_eq, sum_lowDigitsSet_three_add k1 k2]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hu_le := hu_bound u hu
    have h5 := fejerDensity_split_shift_local h5_3 h5_odd (by omega : l0 ≤ l1 + 1) hS5_0
      (q * 3 ^ k1) (by omega : u + 5 ^ l0 ≤ Smax5 + 1)
    have h7 := fejerDensity_split_shift_local h7_3 h7_odd (by omega : m0 ≤ m1 + 1) hS7_0
      (q * 3 ^ k1) (by omega : u + 7 ^ m0 ≤ Smax7 + 1)
    rw [h5, h7]
    dsimp [W]
    ring
  have hsum_s1 : fejerCascadeSum (3 * m) (3 * (s + 1)) ≤
      ∑ q ∈ LowDigitsSet 3 k2, (35 / 12 : ℝ) * (2 : ℝ) ^ k1 * W q := by
    unfold fejerCascadeSum
    rw [← hk_add, hl1_eq, hm1_eq, sum_lowDigitsSet_three_add k1 k2]
    apply Finset.sum_le_sum
    intro q _
    have hinner :
        (∑ u ∈ LowDigitsSet 3 k1,
          fejerDensity 5 l1 (q * 3 ^ k1 + u) * fejerDensity 7 m1 (q * 3 ^ k1 + u)) ≤
        ∑ _u ∈ LowDigitsSet 3 k1, (35 / 12 : ℝ) * W q := by
      apply Finset.sum_le_sum
      intro u hu
      have hu_le := hu_bound u hu
      have h5 := fejerDensity_le_cylDensity_succ h5_3 h5_odd l1 hS5_1
        (q * 3 ^ k1) (by omega : u + 5 ^ l1 ≤ Smax5 + 1)
      have h7 := fejerDensity_le_cylDensity_succ h7_3 h7_odd m1 hS7_1
        (q * 3 ^ k1) (by omega : u + 7 ^ m1 ≤ Smax7 + 1)
      have hr5 : (((5 : ℕ) : ℝ) / (((5 + 1) / 2 : ℕ) : ℝ)) = 5 / 3 := by norm_num
      have hr7 : (((7 : ℕ) : ℝ) / (((7 + 1) / 2 : ℕ) : ℝ)) = 7 / 4 := by norm_num
      rw [hr5] at h5
      rw [hr7] at h7
      have hmul := mul_le_mul h5 h7 (fejerDensity_nonneg _ _ _)
        (mul_nonneg (by norm_num) (cylDensity_nonneg _ _ _))
      dsimp [W]
      linarith
    have h32 : (((3 + 1) / 2 : ℕ) : ℝ) = 2 := by norm_num
    calc (∑ u ∈ LowDigitsSet 3 k1,
          fejerDensity 5 l1 (q * 3 ^ k1 + u) * fejerDensity 7 m1 (q * 3 ^ k1 + u))
        ≤ ∑ _u ∈ LowDigitsSet 3 k1, (35 / 12 : ℝ) * W q := hinner
      _ = (35 / 12 : ℝ) * (2 : ℝ) ^ k1 * W q := by
          rw [Finset.sum_const, card_lowDigitsSet h3_3 h3_odd k1, nsmul_eq_mul, Nat.cast_pow, h32]
          ring
  have hsum_ge :
      ∑ q ∈ LowDigitsSet 3 k2, (1 / 2 : ℝ) * (2 : ℝ) ^ k1 * W q ≤
        fejerCascadeSum (3 * m) (3 * s) := by
    rw [hsum_s]
    apply Finset.sum_le_sum
    intro q _
    have hloc := hlocal (q * 3 ^ k1)
    have hmul := mul_le_mul_of_nonneg_left hloc (hW_nonneg q)
    linarith
  rw [← Finset.mul_sum] at hsum_s1 hsum_ge
  linarith

/-- Reduction of `SolSet` unboundedness to the pointwise lower bound on `fejerLocalFactor`. -/
theorem solSet_unbounded_of_fejerLocalFactor
    (hlocal : ∀ s n0 : ℕ,
      (1 / 2 : ℝ) * (2 : ℝ) ^ (105 * (s + 1)) ≤
        ∑ u ∈ LowDigitsSet 3 (105 * (s + 1)),
          fejerLocalFactor 5 (72 * s) (72 * (s + 1) + 1) (n0 + u) *
            fejerLocalFactor 7 (60 * s) (60 * (s + 1) + 1) (n0 + u)) :
    ∀ C : ℕ, ∃ K : ℕ, C < (SolSet K).card := by
  intro C
  set m := 3 * C + 3
  refine ⟨35 * (3 * m), ?_⟩
  have hrec : ∀ j, j ≤ m →
      (6 / 35 : ℝ) ^ j * fejerCascadeSum (3 * m) (3 * j) ≤ fejerCascadeSum (3 * m) 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hjm
      have h1 := ih (by omega)
      have h2 := fejerCascadeSum_three_period_step m j (by omega) (hlocal j)
      have hcj : (0 : ℝ) ≤ (6 / 35 : ℝ) ^ j := by positivity
      calc (6 / 35 : ℝ) ^ (j + 1) * fejerCascadeSum (3 * m) (3 * (j + 1))
          = (6 / 35 : ℝ) ^ j * ((6 / 35 : ℝ) * fejerCascadeSum (3 * m) (3 * (j + 1))) := by
            rw [pow_succ]; ring
        _ ≤ (6 / 35 : ℝ) ^ j * fejerCascadeSum (3 * m) (3 * j) :=
            mul_le_mul_of_nonneg_left h2 hcj
        _ ≤ fejerCascadeSum (3 * m) 0 := h1
  have hboot := hrec m (le_refl m)
  have hbounds := period_scale_bounds (3 * m)
  have htop := top_scale_sum_eq (35 * (3 * m)) (24 * (3 * m)) (20 * (3 * m))
    hbounds.1 hbounds.2.1
  rw [fejerCascadeSum_top, htop, fejerCascadeSum_zero, ← solSet_card_eq_sum_lowDigitsSet] at hboot
  have hpow8 : (8 : ℝ) ^ m = (2 : ℝ) ^ (3 * m) := by
    rw [pow_mul]
    norm_num
  have hpow43 : (4 / 3 : ℝ) ^ m ≤ (6 / 35 : ℝ) ^ m * (8 : ℝ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h2m : (6 / 35 : ℝ) ^ m * (8 : ℝ) ^ m ≤
      (6 / 35 : ℝ) ^ m * ((2 : ℝ) ^ (35 * (3 * m)) *
        (3 / 5 : ℝ) ^ (24 * (3 * m)) * (4 / 7 : ℝ) ^ (20 * (3 * m))) := by
    rw [hpow8]
    exact mul_le_mul_of_nonneg_left hbounds.2.2 (by positivity)
  have hlt := nat_lt_four_thirds_pow C
  have hreal : (C : ℝ) < ((SolSet (35 * (3 * m))).card : ℝ) := by linarith
  exact_mod_cast hreal

/-- Monotonicity of nonnegative sums over `LowDigitsSet 3` under extending the digit length. -/
theorem sum_lowDigitsSet_three_le_add (k1 k2 : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ LowDigitsSet 3 k1, f n) ≤ ∑ n ∈ LowDigitsSet 3 (k1 + k2), f n := by
  rw [sum_lowDigitsSet_three_add k1 k2]
  have h0_mem : 0 ∈ LowDigitsSet 3 k2 := by
    rw [mem_lowDigitsSet]
    exact ⟨pow_pos (by decide) k2, lowDigits_zero 3⟩
  calc (∑ u ∈ LowDigitsSet 3 k1, f u)
      = ∑ u ∈ LowDigitsSet 3 k1, f (0 * 3 ^ k1 + u) := by simp
    _ ≤ ∑ q ∈ LowDigitsSet 3 k2, ∑ u ∈ LowDigitsSet 3 k1, f (q * 3 ^ k1 + u) := by
        exact Finset.single_le_sum
          (fun q _ => Finset.sum_nonneg fun u _ => hf (q * 3 ^ k1 + u))
          h0_mem

/-- Top-step ratio bound for `fejerCascadeSum`:
`fejerCascadeSum (m + 1) (m + 1) ≤ 3 * fejerCascadeSum (m + 1) m`. -/
theorem fejerCascadeSum_succ_top_le (m : ℕ) :
    fejerCascadeSum (m + 1) (m + 1) ≤ 3 * fejerCascadeSum (m + 1) m := by
  have hb_m := period_scale_bounds m
  have hb_m1 := period_scale_bounds (m + 1)
  have htop_m1 := top_scale_sum_eq (35 * (m + 1)) (24 * (m + 1)) (20 * (m + 1))
    hb_m1.1 hb_m1.2.1
  have htop_m := top_scale_sum_eq (35 * m) (24 * m) (20 * m) hb_m.1 hb_m.2.1
  have hsub : fejerCascadeSum m m ≤ fejerCascadeSum (m + 1) m := by
    unfold fejerCascadeSum
    have hsplit : 35 * (m + 1) = 35 * m + 35 := by omega
    rw [hsplit]
    exact sum_lowDigitsSet_three_le_add (35 * m) 35 _
      (fun n => mul_nonneg (fejerDensity_nonneg _ _ _) (fejerDensity_nonneg _ _ _))
  rw [fejerCascadeSum_top (m + 1), htop_m1]
  rw [fejerCascadeSum_top m, htop_m] at hsub
  have hfactor :
      (2 : ℝ) ^ (35 * (m + 1)) * (3 / 5 : ℝ) ^ (24 * (m + 1)) * (4 / 7 : ℝ) ^ (20 * (m + 1)) =
      ((2 : ℝ) ^ 35 * (3 / 5 : ℝ) ^ 24 * (4 / 7 : ℝ) ^ 20) *
        ((2 : ℝ) ^ (35 * m) * (3 / 5 : ℝ) ^ (24 * m) * (4 / 7 : ℝ) ^ (20 * m)) := by
    have h35 : 35 * (m + 1) = 35 * m + 35 := by omega
    have h24 : 24 * (m + 1) = 24 * m + 24 := by omega
    have h20 : 20 * (m + 1) = 20 * m + 20 := by omega
    rw [h35, h24, h20, pow_add, pow_add, pow_add]
    ring
  have hconst : (2 : ℝ) ^ 35 * (3 / 5 : ℝ) ^ 24 * (4 / 7 : ℝ) ^ 20 ≤ 3 := by norm_num
  have hpos_m : (0 : ℝ) ≤ (2 : ℝ) ^ (35 * m) * (3 / 5 : ℝ) ^ (24 * m) * (4 / 7 : ℝ) ^ (20 * m) := by
    positivity
  have hle3 :
      (2 : ℝ) ^ (35 * (m + 1)) * (3 / 5 : ℝ) ^ (24 * (m + 1)) * (4 / 7 : ℝ) ^ (20 * (m + 1)) ≤
      3 * ((2 : ℝ) ^ (35 * m) * (3 / 5 : ℝ) ^ (24 * m) * (4 / 7 : ℝ) ^ (20 * m)) := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_right hconst hpos_m
  linarith

/-- Two-step difference bound for `fejerCascadeSum (m + 1)` from the local difference of `fejerLocalFactor`. -/
theorem fejerCascadeSum_two_step_diff (m s : ℕ) (hs : s < m)
    (hlocal : ∀ n0 : ℕ,
      (∑ u ∈ LowDigitsSet 3 (35 * (s + 2) - 3),
        (fejerLocalFactor 5 (24 * (s + 1)) (24 * (s + 2) - 1) (n0 + u) *
          fejerLocalFactor 7 (20 * (s + 1)) (20 * (s + 2) - 1) (n0 + u) -
         fejerLocalFactor 5 (24 * s) (24 * (s + 2) - 1) (n0 + u) *
          fejerLocalFactor 7 (20 * s) (20 * (s + 2) - 1) (n0 + u))) ≤
      (16 / 11025 : ℝ) * (2 : ℝ) ^ (35 * (s + 2) - 3)) :
    fejerCascadeSum (m + 1) (s + 1) - fejerCascadeSum (m + 1) s ≤
      (2 / 27 : ℝ) * fejerCascadeSum (m + 1) (s + 2) := by
  obtain ⟨k1, hk1_def⟩ : ∃ k1, k1 = 35 * (s + 2) - 3 := ⟨_, rfl⟩
  obtain ⟨k2, hk2_def⟩ : ∃ k2, k2 = 35 * (m + 1) - k1 := ⟨_, rfl⟩
  have hk_add : k1 + k2 = 35 * (m + 1) := by omega
  obtain ⟨l0, hl0_def⟩ : ∃ l0, l0 = 24 * s := ⟨_, rfl⟩
  obtain ⟨m0, hm0_def⟩ : ∃ m0, m0 = 20 * s := ⟨_, rfl⟩
  obtain ⟨l1, hl1_def⟩ : ∃ l1, l1 = 24 * (s + 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1_def⟩ : ∃ m1, m1 = 20 * (s + 1) := ⟨_, rfl⟩
  obtain ⟨l2, hl2_def⟩ : ∃ l2, l2 = 24 * (s + 2) - 1 := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ m2, m2 = 20 * (s + 2) - 1 := ⟨_, rfl⟩
  rw [← hk1_def, ← hl0_def, ← hl1_def, ← hl2_def, ← hm0_def, ← hm1_def, ← hm2_def] at hlocal
  have hl2_succ : l2 + 1 = 24 * (s + 2) := by omega
  have hm2_succ : m2 + 1 = 20 * (s + 2) := by omega
  have h5_3 : (3 : ℕ) ≤ 5 := by decide
  have h5_5 : (5 : ℕ) ≤ 5 := by decide
  have h5_odd : Odd 5 := by decide
  have h7_3 : (3 : ℕ) ≤ 7 := by decide
  have h7_5 : (5 : ℕ) ≤ 7 := by decide
  have h7_odd : Odd 7 := by decide
  have h3_3 : (3 : ℕ) ≤ 3 := by decide
  have h3_odd : Odd 3 := by decide
  have hb_s2 := period_scale_bounds (s + 2)
  have hk1_5 : 27 * 3 ^ k1 ≤ 5 * 5 ^ l2 := by
    have hb1 := hb_s2.1
    have h1 : 35 * (s + 2) = k1 + 3 := by omega
    have h2 : 3 ^ (k1 + 3) = 27 * 3 ^ k1 := by rw [pow_add]; ring
    have h3 : 5 ^ (24 * (s + 2)) = 5 * 5 ^ l2 := by
      rw [← hl2_succ, pow_succ']
    rw [h1, h2, h3] at hb1
    exact hb1
  have hk1_7 : 27 * 3 ^ k1 ≤ 7 * 7 ^ m2 := by
    have hb2 := hb_s2.2.1
    have h1 : 35 * (s + 2) = k1 + 3 := by omega
    have h2 : 3 ^ (k1 + 3) = 27 * 3 ^ k1 := by rw [pow_add]; ring
    have h3 : 7 ^ (20 * (s + 2)) = 7 * 7 ^ m2 := by
      rw [← hm2_succ, pow_succ']
    rw [h1, h2, h3] at hb2
    exact hb2
  have hl1_small : 25 * 5 ^ l1 ≤ 5 ^ l2 := by
    calc 25 * 5 ^ l1 = 5 ^ (2 + l1) := by rw [pow_add]; ring
      _ ≤ 5 ^ l2 := Nat.pow_le_pow_right (by decide) (by omega)
  have hm1_small : 49 * 7 ^ m1 ≤ 7 ^ m2 := by
    calc 49 * 7 ^ m1 = 7 ^ (2 + m1) := by rw [pow_add]; ring
      _ ≤ 7 ^ m2 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨Smax5, hSmax5⟩ : ∃ Smax5, Smax5 = (3 ^ k1 - 1) / 2 + 5 ^ l1 := ⟨_, rfl⟩
  obtain ⟨Smax7, hSmax7⟩ : ∃ Smax7, Smax7 = (3 ^ k1 - 1) / 2 + 7 ^ m1 := ⟨_, rfl⟩
  have hl0_le_l1 : l0 ≤ l1 := by omega
  have hm0_le_m1 : m0 ≤ m1 := by omega
  have hpow5_01 : 5 ^ l0 ≤ 5 ^ l1 := Nat.pow_le_pow_right (by decide) hl0_le_l1
  have hpow7_01 : 7 ^ m0 ≤ 7 ^ m1 := Nat.pow_le_pow_right (by decide) hm0_le_m1
  have hpos5_0 : 0 < 5 ^ l0 := pow_pos (by decide) l0
  have hpos7_0 : 0 < 7 ^ m0 := pow_pos (by decide) m0
  have hS5_1 : 2 * Smax5 + 5 ^ l1 ≤ 5 ^ l2 := by omega
  have hS7_1 : 2 * Smax7 + 7 ^ m1 ≤ 7 ^ m2 := by omega
  have hS5_0 : 2 * Smax5 + 5 ^ l0 ≤ 5 ^ l2 := by omega
  have hS7_0 : 2 * Smax7 + 7 ^ m0 ≤ 7 ^ m2 := by omega
  have hSmax5_lt : Smax5 < 5 ^ l2 := by omega
  have hSmax7_lt : Smax7 < 7 ^ m2 := by omega
  set W : ℕ → ℝ := fun q =>
    cylDensity 5 l2 (q * 3 ^ k1 + Smax5) * cylDensity 7 m2 (q * 3 ^ k1 + Smax7)
  have hW_nonneg : ∀ q, 0 ≤ W q := fun q =>
    mul_nonneg (cylDensity_nonneg _ _ _) (cylDensity_nonneg _ _ _)
  have hu_bound : ∀ u ∈ LowDigitsSet 3 k1, u ≤ (3 ^ k1 - 1) / 2 := by
    intro u hu
    rw [mem_lowDigitsSet] at hu
    have hhalf := lowDigits_le_half_pow h3_3 h3_odd k1 u hu.1 hu.2
    omega
  have hsum_s0 : fejerCascadeSum (m + 1) s =
      ∑ q ∈ LowDigitsSet 3 k2, W q *
        (∑ u ∈ LowDigitsSet 3 k1,
          fejerLocalFactor 5 l0 l2 (q * 3 ^ k1 + u) *
            fejerLocalFactor 7 m0 m2 (q * 3 ^ k1 + u)) := by
    unfold fejerCascadeSum
    rw [← hk_add, ← hl0_def, ← hm0_def, sum_lowDigitsSet_three_add k1 k2]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hu_le := hu_bound u hu
    have h5 := fejerDensity_split_shift_local h5_3 h5_odd (by omega : l0 ≤ l2) hS5_0
      (q * 3 ^ k1) (by omega : u + 5 ^ l0 ≤ Smax5 + 1)
    have h7 := fejerDensity_split_shift_local h7_3 h7_odd (by omega : m0 ≤ m2) hS7_0
      (q * 3 ^ k1) (by omega : u + 7 ^ m0 ≤ Smax7 + 1)
    rw [h5, h7]
    dsimp [W]
    ring
  have hsum_s1 : fejerCascadeSum (m + 1) (s + 1) =
      ∑ q ∈ LowDigitsSet 3 k2, W q *
        (∑ u ∈ LowDigitsSet 3 k1,
          fejerLocalFactor 5 l1 l2 (q * 3 ^ k1 + u) *
            fejerLocalFactor 7 m1 m2 (q * 3 ^ k1 + u)) := by
    unfold fejerCascadeSum
    rw [← hk_add, ← hl1_def, ← hm1_def, sum_lowDigitsSet_three_add k1 k2]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hu_le := hu_bound u hu
    have h5 := fejerDensity_split_shift_local h5_3 h5_odd (by omega : l1 ≤ l2) hS5_1
      (q * 3 ^ k1) (by omega : u + 5 ^ l1 ≤ Smax5 + 1)
    have h7 := fejerDensity_split_shift_local h7_3 h7_odd (by omega : m1 ≤ m2) hS7_1
      (q * 3 ^ k1) (by omega : u + 7 ^ m1 ≤ Smax7 + 1)
    rw [h5, h7]
    dsimp [W]
    ring
  have hdiff_le : fejerCascadeSum (m + 1) (s + 1) - fejerCascadeSum (m + 1) s ≤
      ∑ q ∈ LowDigitsSet 3 k2, (16 / 11025 : ℝ) * (2 : ℝ) ^ k1 * W q := by
    rw [hsum_s1, hsum_s0, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro q _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hloc := hlocal (q * 3 ^ k1)
    have hmul := mul_le_mul_of_nonneg_left hloc (hW_nonneg q)
    linarith
  have hsum_s2 :
      ∑ q ∈ LowDigitsSet 3 k2, (24 / 1225 : ℝ) * (2 : ℝ) ^ k1 * W q ≤
        fejerCascadeSum (m + 1) (s + 2) := by
    unfold fejerCascadeSum
    rw [← hk_add, ← hl2_succ, ← hm2_succ, sum_lowDigitsSet_three_add k1 k2]
    apply Finset.sum_le_sum
    intro q _
    have hinner :
        (∑ _u ∈ LowDigitsSet 3 k1, (24 / 1225 : ℝ) * W q) ≤
          ∑ u ∈ LowDigitsSet 3 k1,
            fejerDensity 5 (l2 + 1) (q * 3 ^ k1 + u) *
              fejerDensity 7 (m2 + 1) (q * 3 ^ k1 + u) := by
      apply Finset.sum_le_sum
      intro u hu
      have hu_le := hu_bound u hu
      have h5 := cylDensity_le_fejerDensity_succ h5_5 h5_odd l2 (q * 3 ^ k1)
        (by omega : u ≤ Smax5) hSmax5_lt
      have h7 := cylDensity_le_fejerDensity_succ h7_5 h7_odd m2 (q * 3 ^ k1)
        (by omega : u ≤ Smax7) hSmax7_lt
      have hr5 : (((5 : ℕ) : ℝ) ^ 2 / (((((5 - 1) / 2 - 1 : ℕ) : ℝ) * (((5 + 1) / 2 : ℕ) : ℝ)))) =
          25 / 3 := by norm_num
      have hr7 : (((7 : ℕ) : ℝ) ^ 2 / (((((7 - 1) / 2 - 1 : ℕ) : ℝ) * (((7 + 1) / 2 : ℕ) : ℝ)))) =
          49 / 8 := by norm_num
      rw [hr5] at h5
      rw [hr7] at h7
      have hmul := mul_le_mul h5 h7 (cylDensity_nonneg _ _ _)
        (mul_nonneg (by norm_num) (fejerDensity_nonneg _ _ _))
      dsimp [W]
      linarith
    have h32 : (((3 + 1) / 2 : ℕ) : ℝ) = 2 := by norm_num
    calc (24 / 1225 : ℝ) * (2 : ℝ) ^ k1 * W q
        = ∑ _u ∈ LowDigitsSet 3 k1, (24 / 1225 : ℝ) * W q := by
          rw [Finset.sum_const, card_lowDigitsSet h3_3 h3_odd k1, nsmul_eq_mul, Nat.cast_pow, h32]
          ring
      _ ≤ ∑ u ∈ LowDigitsSet 3 k1,
            fejerDensity 5 (l2 + 1) (q * 3 ^ k1 + u) *
              fejerDensity 7 (m2 + 1) (q * 3 ^ k1 + u) := hinner
  rw [← Finset.mul_sum] at hdiff_le hsum_s2
  linarith

/-- Reduction of `SolSet` unboundedness to the pointwise difference bound on `fejerLocalFactor`. -/
theorem solSet_unbounded_of_fejerLocalFactor_diff
    (hlocal : ∀ s n0 : ℕ,
      (∑ u ∈ LowDigitsSet 3 (35 * (s + 2) - 3),
        (fejerLocalFactor 5 (24 * (s + 1)) (24 * (s + 2) - 1) (n0 + u) *
          fejerLocalFactor 7 (20 * (s + 1)) (20 * (s + 2) - 1) (n0 + u) -
         fejerLocalFactor 5 (24 * s) (24 * (s + 2) - 1) (n0 + u) *
          fejerLocalFactor 7 (20 * s) (20 * (s + 2) - 1) (n0 + u))) ≤
      (16 / 11025 : ℝ) * (2 : ℝ) ^ (35 * (s + 2) - 3)) :
    ∀ C : ℕ, ∃ K : ℕ, C < (SolSet K).card := by
  intro C
  obtain ⟨m, hm_def⟩ : ∃ m, m = 3 * C + 3 := ⟨_, rfl⟩
  refine ⟨35 * (m + 1), ?_⟩
  have hstep : ∀ s : ℕ, s < m →
      fejerCascadeSum (m + 1) (s + 1) - fejerCascadeSum (m + 1) s ≤
        (2 / 9 : ℝ) * fejerCascadeSum (m + 1) (min (s + 2) m) := by
    intro s hs
    have hdiff := fejerCascadeSum_two_step_diff m s hs (hlocal s)
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hs) with hlt | heq
    · have hmin : min (s + 2) m = s + 2 := by omega
      rw [hmin]
      have hnonneg := fejerCascadeSum_nonneg (m + 1) (s + 2)
      linarith
    · have hmin : min (s + 2) m = m := by omega
      have hs2 : s + 2 = m + 1 := by omega
      rw [hmin]
      rw [hs2] at hdiff
      have htop_le := fejerCascadeSum_succ_top_le m
      linarith
  have hboot := (cascade_bootstrap_const_lookahead m (fejerCascadeSum (m + 1)) (2 / 3) (2 / 9)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j _ => fejerCascadeSum_nonneg (m + 1) j) hstep).2
  have hsub : fejerCascadeSum m m ≤ fejerCascadeSum (m + 1) m := by
    unfold fejerCascadeSum
    have hsplit : 35 * (m + 1) = 35 * m + 35 := by omega
    rw [hsplit]
    exact sum_lowDigitsSet_three_le_add (35 * m) 35 _
      (fun n => mul_nonneg (fejerDensity_nonneg _ _ _) (fejerDensity_nonneg _ _ _))
  have hbounds := period_scale_bounds m
  have htop := top_scale_sum_eq (35 * m) (24 * m) (20 * m) hbounds.1 hbounds.2.1
  rw [fejerCascadeSum_top m, htop] at hsub
  rw [fejerCascadeSum_zero (m + 1), ← solSet_card_eq_sum_lowDigitsSet] at hboot
  have hpow : (4 / 3 : ℝ) ^ m = (2 / 3 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  have h2m : (2 / 3 : ℝ) ^ m * (2 : ℝ) ^ m ≤
      (2 / 3 : ℝ) ^ m * fejerCascadeSum (m + 1) m := by
    have hle : (2 : ℝ) ^ m ≤ fejerCascadeSum (m + 1) m := le_trans hbounds.2.2 hsub
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hlt := nat_lt_four_thirds_pow C
  rw [← hm_def] at hlt
  have hreal : (C : ℝ) < ((SolSet (35 * (m + 1))).card : ℝ) := by linarith
  exact_mod_cast hreal

/-- Telescoping shift bound for a `[0, 1]`-valued function over `Finset.range L`. -/
theorem abs_sum_range_shift_sub_le (L x u0 : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |(∑ r ∈ Finset.range L, f (x + u0 + r)) - (∑ r ∈ Finset.range L, f (x + r))| ≤ (u0 : ℝ) := by
  induction u0 with
  | zero =>
    simp
  | succ u ih =>
    have hstep :
        (∑ r ∈ Finset.range L, f (x + (u + 1) + r)) - (∑ r ∈ Finset.range L, f (x + u + r)) =
          f (x + u + L) - f (x + u) := by
      have h1 : ∑ r ∈ Finset.range (L + 1), f (x + u + r) =
          (∑ r ∈ Finset.range L, f (x + u + r)) + f (x + u + L) :=
        Finset.sum_range_succ (fun r => f (x + u + r)) L
      have h2 : ∑ r ∈ Finset.range (L + 1), f (x + u + r) =
          (∑ r ∈ Finset.range L, f (x + u + (r + 1))) + f (x + u + 0) :=
        Finset.sum_range_succ' (fun r => f (x + u + r)) L
      have hcongr : (∑ r ∈ Finset.range L, f (x + u + (r + 1))) =
          ∑ r ∈ Finset.range L, f (x + (u + 1) + r) := by
        apply Finset.sum_congr rfl
        intro r _
        congr 1
        omega
      rw [hcongr, add_zero] at h2
      linarith
    have h1_abs : |f (x + u + L) - f (x + u)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hf0 (x + u + L), hf1 (x + u)],
             by linarith [hf1 (x + u + L), hf0 (x + u)]⟩
    calc |(∑ r ∈ Finset.range L, f (x + (u + 1) + r)) - (∑ r ∈ Finset.range L, f (x + r))|
        = |((∑ r ∈ Finset.range L, f (x + (u + 1) + r)) - (∑ r ∈ Finset.range L, f (x + u + r))) +
            ((∑ r ∈ Finset.range L, f (x + u + r)) - (∑ r ∈ Finset.range L, f (x + r)))| := by ring_nf
      _ ≤ |(∑ r ∈ Finset.range L, f (x + (u + 1) + r)) - (∑ r ∈ Finset.range L, f (x + u + r))| +
            |(∑ r ∈ Finset.range L, f (x + u + r)) - (∑ r ∈ Finset.range L, f (x + r))| :=
          abs_add_le _ _
      _ ≤ 1 + (u : ℝ) := by
          rw [hstep]
          linarith
      _ = ((u + 1 : ℕ) : ℝ) := by push_cast; ring

theorem fejerLocalFactor_nonneg (b l0 l1 x : ℕ) : 0 ≤ fejerLocalFactor b l0 l1 x := by
  classical
  unfold fejerLocalFactor
  refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
  exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num

theorem fejerLocalFactor_le {b : ℕ} (hb : 0 < b) (l0 l1 x : ℕ) :
    fejerLocalFactor b l0 l1 x ≤ ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) := by
  classical
  unfold fejerLocalFactor
  have hsum :
      (∑ r ∈ Finset.range (b ^ l0),
        if ((x + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0) ≤
      (b : ℝ) ^ l0 := by
    calc (∑ r ∈ Finset.range (b ^ l0),
          if ((x + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0)
        ≤ ∑ _r ∈ Finset.range (b ^ l0), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro r _
          split_ifs <;> norm_num
      _ = (b : ℝ) ^ l0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hpos_b : (0 : ℝ) < (b : ℝ) ^ l0 := by positivity
  calc (1 / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
        (∑ r ∈ Finset.range (b ^ l0),
          if ((x + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0)
      ≤ (1 / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) * (b : ℝ) ^ l0 := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) := by
        field_simp

/-- Physical-space Lipschitz bound for `fejerLocalFactor`. -/
theorem abs_fejerLocalFactor_add_sub_le (b l0 l1 x u0 : ℕ) :
    |fejerLocalFactor b l0 l1 (x + u0) - fejerLocalFactor b l0 l1 x| ≤
      ((u0 : ℝ) / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) := by
  classical
  unfold fejerLocalFactor
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
  have hshift := abs_sum_range_shift_sub_le (b ^ l0) x u0
    (fun z => if (z / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0)
    (fun z => by split_ifs <;> norm_num)
    (fun z => by split_ifs <;> norm_num)
  calc (1 / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) *
        |(∑ r ∈ Finset.range (b ^ l0),
            if ((x + u0 + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0) -
          (∑ r ∈ Finset.range (b ^ l0),
            if ((x + r) / b ^ l0) % b ^ (l1 - l0) ∈ LowDigitsSet b (l1 - l0) then (1 : ℝ) else 0)|
      ≤ (1 / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) * (u0 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = ((u0 : ℝ) / (b : ℝ) ^ l0) * ((b : ℝ) / (((b + 1) / 2 : ℕ) : ℝ)) ^ (l1 - l0) := by
        ring

end Erdos376
