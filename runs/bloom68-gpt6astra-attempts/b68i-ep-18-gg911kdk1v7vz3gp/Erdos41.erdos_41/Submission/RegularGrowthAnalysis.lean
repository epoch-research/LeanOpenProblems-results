import Submission.Preliminaries

/-!
# Analytic estimates for the regular-growth special case of Erdős 41

This file does not assume or prove the full liminf statement.  Its estimates
will be applied only when the normalized counting function has a limit.
-/

open Filter Set

namespace Erdos41Tools.RegularGrowth

noncomputable def root (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)

lemma root_nonneg (n : ℕ) : 0 ≤ root n := by
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma root_pos {n : ℕ} (hn : 0 < n) : 0 < root n :=
  denominator_pos n hn

lemma root_cube (n : ℕ) : root n ^ 3 = (n : ℝ) :=
  denominator_cube n

lemma root_mono {m n : ℕ} (h : m ≤ n) : root m ≤ root n := by
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)

lemma root_perfect_cube (n : ℕ) : root (n ^ 3) = (n : ℝ) := by
  unfold root
  push_cast
  simpa [one_div] using
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by decide : (3 : ℕ) ≠ 0)

/-- Convergence gives simultaneous counting estimates at every sufficiently
large integer, not merely along the shell endpoints. -/
lemma uniform_count_estimates (A : Set ℕ) {c ε : ℝ}
    (hlim : Tendsto (ratio A) atTop (nhds c)) (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M,
      (c - ε) * root n ≤ ((A ∩ Icc 1 n).ncard : ℝ) ∧
      ((A ∩ Icc 1 n).ncard : ℝ) ≤ (c + ε) * root n := by
  have hlo := (tendsto_order.1 hlim).1 (c - ε) (by linarith)
  have hhi := (tendsto_order.1 hlim).2 (c + ε) (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlo.and hhi)
  refine ⟨max M 1, le_max_right _ _, ?_⟩
  intro n hn
  have hnM : M ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (by omega : 0 < max M 1) hn
  have hp := root_pos hnpos
  have h := hM n hnM
  change c - ε < ((A ∩ Icc 1 n).ncard : ℝ) / root n ∧
    ((A ∩ Icc 1 n).ncard : ℝ) / root n < c + ε at h
  exact ⟨((lt_div_iff₀ hp).1 h.1).le, ((div_lt_iff₀ hp).1 h.2).le⟩

/-- The number of elements in `(L,U]` is the difference of the two positive
prefix counts, expressed without truncated subtraction. -/
lemma interval_count_add (A : Set ℕ) {L U : ℕ} (hLU : L ≤ U) :
    (A ∩ Ioc L U).ncard + (A ∩ Icc 1 L).ncard = (A ∩ Icc 1 U).ncard := by
  have hUnion : (A ∩ Ioc L U) ∪ (A ∩ Icc 1 L) = A ∩ Icc 1 U := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx]
      omega
    · simp [hx]
  have hd : Disjoint (A ∩ Ioc L U) (A ∩ Icc 1 L) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_, hx, _⟩ ⟨_, _, hx'⟩
    omega
  rw [← hUnion, Set.ncard_union_eq hd
    ((Set.finite_Ioc _ _).subset Set.inter_subset_right)
    (truncation_finite A L)]

lemma interval_count_lower (A : Set ℕ) {L U : ℕ} {c ε : ℝ}
    (hLU : L ≤ U)
    (hU : (c - ε) * root U ≤ ((A ∩ Icc 1 U).ncard : ℝ))
    (hL : ((A ∩ Icc 1 L).ncard : ℝ) ≤ (c + ε) * root L) :
    c * (root U - root L) - ε * (root U + root L) ≤
      ((A ∩ Ioc L U).ncard : ℝ) := by
  have h : ((A ∩ Ioc L U).ncard : ℝ) + (A ∩ Icc 1 L).ncard =
      (A ∩ Icc 1 U).ncard := by exact_mod_cast interval_count_add A hLU
  nlinarith

/-- A perfect-cube comparison avoids manipulating real fractional powers. -/
lemma root_le_of_le_cube {u m : ℕ} (h : u ≤ m ^ 3) : root u ≤ (m : ℝ) := by
  calc
    root u ≤ root (m ^ 3) := root_mono h
    _ = m := root_perfect_cube m

/-- The exact difference-of-cubes identity gives a lower bound for a window
of length `N³`, uniformly up to height `(3jN)³`. -/
lemma window_root_gap {u j N : ℕ} (hN : 0 < N)
    (hlo : N ^ 3 ≤ u) (hhi : u ≤ (3 * j * N) ^ 3) :
    (N : ℝ) ≤ 27 * (j : ℝ) ^ 2 * (root u - root (u - N ^ 3)) := by
  let r := root u
  let s := root (u - N ^ 3)
  let B : ℝ := 3 * j * N
  have hr0 : 0 ≤ r := root_nonneg _
  have hs0 : 0 ≤ s := root_nonneg _
  have hsr : s ≤ r := root_mono (Nat.sub_le _ _)
  have hrB : r ≤ B := by
    simpa [B, Nat.cast_mul] using root_le_of_le_cube hhi
  have hsB : s ≤ B := hsr.trans hrB
  have hB0 : 0 ≤ B := hr0.trans hrB
  have hr2 : r ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hr0 hrB 2
  have hs2 : s ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs0 hsB 2
  have hrs : r * s ≤ B ^ 2 := by
    simpa only [pow_two] using mul_le_mul hrB hsB hs0 hB0
  have hD : r ^ 2 + r * s + s ^ 2 ≤ 27 * (j : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
    dsimp [B] at hr2 hs2 hrs
    nlinarith
  have hid : (r - s) * (r ^ 2 + r * s + s ^ 2) = (N : ℝ) ^ 3 := by
    have hr := root_cube u
    have hs := root_cube (u - N ^ 3)
    rw [Nat.cast_sub hlo, Nat.cast_pow] at hs
    dsimp [r, s]
    nlinarith only [hr, hs]
  have hg : (N : ℝ) ^ 3 ≤
      (r - s) * (27 * (j : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hsr)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hNp)).mp
  change (N : ℝ) * (N : ℝ) ^ 2 ≤ (27 * (j : ℝ) ^ 2 * (r - s)) * (N : ℝ) ^ 2
  nlinarith only [hg]

/-- Shells with exact cube endpoints contain a fixed fraction of their
predicted number of points. -/
lemma shell_count_lower (A : Set ℕ) {c ε : ℝ} {M j N : ℕ}
    (hest : ∀ n ≥ M,
      (c - ε) * root n ≤ ((A ∩ Icc 1 n).ncard : ℝ) ∧
      ((A ∩ Icc 1 n).ncard : ℝ) ≤ (c + ε) * root n)
    (hM : M ≤ (j * N) ^ 3) (hε : 6 * ε ≤ c) :
    c * j * N ≤ 2 * ((A ∩ Ioc ((j * N) ^ 3) ((2 * j * N) ^ 3)).ncard : ℝ) := by
  have hLU : (j * N) ^ 3 ≤ (2 * j * N) ^ 3 := by
    gcongr
    omega
  have h := interval_count_lower A hLU
    (hest _ (hM.trans hLU)).1 (hest _ hM).2
  rw [root_perfect_cube, root_perfect_cube] at h
  push_cast at h
  have hjN : (0 : ℝ) ≤ (j : ℝ) * N := by positivity
  have he := mul_le_mul_of_nonneg_right hε hjN
  nlinarith only [h, he]

/-- Window counts, with the error small relative to the cube of the shell
scale.  The multiplicative form avoids any rounding of a real lower bound. -/
lemma window_count_lower (A : Set ℕ) {c ε : ℝ} {M u j N : ℕ}
    (hc : 0 ≤ c) (hε0 : 0 ≤ ε) (hN : 0 < N)
    (hest : ∀ n ≥ M,
      (c - ε) * root n ≤ ((A ∩ Icc 1 n).ncard : ℝ) ∧
      ((A ∩ Icc 1 n).ncard : ℝ) ≤ (c + ε) * root n)
    (hM : M ≤ u - N ^ 3) (hlo : N ^ 3 ≤ u)
    (hhi : u ≤ (3 * j * N) ^ 3) (herr : 324 * ε * (j : ℝ) ^ 3 ≤ c) :
    c * N ≤ 54 * (j : ℝ) ^ 2 * ((A ∩ Ioc (u - N ^ 3) u).ncard : ℝ) := by
  have hgap := window_root_gap hN hlo hhi
  have hbound : root u + root (u - N ^ 3) ≤ 6 * (j : ℝ) * N := by
    have hu := root_le_of_le_cube hhi
    have hv := (root_mono (Nat.sub_le u (N ^ 3))).trans hu
    push_cast at hu hv
    linarith
  have hcount := interval_count_lower A (Nat.sub_le u (N ^ 3))
    (hest _ (hM.trans (Nat.sub_le _ _))).1 (hest _ hM).2
  have hcGap := mul_le_mul_of_nonneg_left hgap hc
  have heBound := mul_le_mul_of_nonneg_left hbound hε0
  have hcount' : c * (root u - root (u - N ^ 3)) - 6 * ε * j * N ≤
      ((A ∩ Ioc (u - N ^ 3) u).ncard : ℝ) := by
    nlinarith only [hcount, heBound]
  have hscaled := mul_le_mul_of_nonneg_left hcount'
    (show 0 ≤ 54 * (j : ℝ) ^ 2 by positivity)
  have herrN := mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg (α := ℝ) N)
  nlinarith only [hcGap, hscaled, herrN]

end Erdos41Tools.RegularGrowth
