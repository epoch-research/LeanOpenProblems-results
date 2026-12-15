import FormalConjecturesUtil
import Submission.WBuf
import Submission.Bridge

/-!
# Buffered Telescope Evaluation on Valid Gap Sequences

This file connects the combinatorial recurrence `W_buf` from `Submission.WBuf` with the bridge
avoidance condition `IsValidGap` from `Submission.Bridge`.
-/

namespace Erdos1

open scoped BigOperators

/--
A nonnegative 1-Lipschitz walk `D : ℕ → ℤ` belongs to the normalized tent family `IsInD k q D`
if it is supported on `{0, ..., k - 1}`, starts and ends with step at most `1`, has unit step
differences `|D z - D (z + 1)| ≤ 1`, and is non-increasing on `{k - q + 1, ..., k - 1}`.
-/
def IsInD (k q : ℕ) (D : ℕ → ℤ) : Prop :=
  (∀ z, 0 ≤ D z) ∧
  (∀ z ≥ k, D z = 0) ∧
  D 0 ≤ 1 ∧
  (∀ z < k, |D z - D (z + 1)| ≤ 1) ∧
  (∀ z, k - q + 1 ≤ z → z < k → D z ≤ D (z - 1))

/--
Coordinatewise ceiling `U_D k q` of `IsInD k q`.
-/
def U_D (k q z : ℕ) : ℤ :=
  if z < k then min (min ((z : ℤ) + 1) ((k : ℤ) - (z : ℤ))) ((k : ℤ) - (q : ℤ) + 1)
  else 0

/--
The zero walk belongs to `IsInD k q` for all `k` and `q`.
-/
lemma isInD_zero (k q : ℕ) : IsInD k q (fun _ => 0) := by
  refine ⟨fun _ => le_rfl, fun _ _ => rfl, by decide, fun _ _ => by simp, fun _ _ _ => le_rfl⟩

/--
Every walk `D` in `IsInD k q` is bounded above by `z + 1` at coordinate `z`.
-/
lemma isInD_le_add_one {k q : ℕ} {D : ℕ → ℤ} (hD : IsInD k q D) (z : ℕ) :
    D z ≤ (z : ℤ) + 1 := by
  induction z with
  | zero =>
    simpa using hD.2.2.1
  | succ z ih =>
    by_cases hz : z < k
    · have hstep := (abs_le.mp (hD.2.2.2.1 z hz)).1
      push_cast
      linarith
    · have hzero : D (z + 1) = 0 := hD.2.1 (z + 1) (by omega)
      rw [hzero]
      omega

/--
Every walk `D` in `IsInD k q` is bounded above by `k - z` on `z ≤ k`.
-/
lemma isInD_le_sub {k q : ℕ} {D : ℕ → ℤ} (hD : IsInD k q D) {z : ℕ} (hz : z ≤ k) :
    D z ≤ (k : ℤ) - (z : ℤ) := by
  obtain ⟨d, rfl⟩ : ∃ d, z = k - d := ⟨k - z, by omega⟩
  clear hz
  induction d with
  | zero =>
    have hzero : D k = 0 := hD.2.1 k le_rfl
    simp [hzero]
  | succ d ih =>
    by_cases hlt : d < k
    · have hstep := (abs_le.mp (hD.2.2.2.1 (k - (d + 1)) (by omega))).2
      have hsucc : k - (d + 1) + 1 = k - d := by omega
      rw [hsucc] at hstep
      omega
    · have heq : k - (d + 1) = k - d := by omega
      rw [heq]
      exact ih

/--
For any `y ≥ 2` with `y ≤ k` and any `D` in `IsInD (y - 1) qp`, `e_y - D` is a non-zero bridge, so
under `IsValidGap k g` its dot product with `g` cannot equal `g y`.
-/
lemma dot_ne_gap_of_isInD {k y qp : ℕ} {g : ℕ → ℕ} {D : ℕ → ℤ}
    (hg : IsValidGap k g) (hy2 : 2 ≤ y) (hyk : y ≤ k) (hD : IsInD (y - 1) qp D) :
    ∑ z ∈ Finset.range (k + 1), D z * (g z : ℤ) ≠ (g y : ℤ) := by
  intro heq
  let W : ℕ → ℤ := fun z => (if z = y then 1 else 0) - D z
  have hW_end : W (k + 1) = 0 := by
    have hk1 : k + 1 ≠ y := by omega
    have hDk1 : D (k + 1) = 0 := hD.2.1 (k + 1) (by omega)
    simp [W, hk1, hDk1]
  have hW_step : ∀ z ≤ k, |W z - W (z + 1)| ≤ 1 := by
    intro z hz
    dsimp [W]
    by_cases hzy : z < y - 1
    · have hy1 : z ≠ y := by omega
      have hy2' : z + 1 ≠ y := by omega
      rw [if_neg hy1, if_neg hy2']
      have hsub : (0 - D z) - (0 - D (z + 1)) = -(D z - D (z + 1)) := by ring
      rw [hsub, abs_neg]
      exact hD.2.2.2.1 z hzy
    · have hDz : D z = 0 := hD.2.1 z (by omega)
      have hDz1 : D (z + 1) = 0 := hD.2.1 (z + 1) (by omega)
      rw [hDz, hDz1, sub_zero, sub_zero]
      split_ifs <;> norm_num
  have hW_sum : ∑ z ∈ Finset.range (k + 1), W z * (g z : ℤ) = 0 := by
    have hsplit : ∀ z ∈ Finset.range (k + 1),
        W z * (g z : ℤ) = (if z = y then (g z : ℤ) else 0) - D z * (g z : ℤ) := by
      intro z _
      dsimp [W]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hy_mem : y ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) y (fun z => (g z : ℤ)), if_pos hy_mem, heq, sub_self]
  have hWy := hg.2 W hW_end hW_step hW_sum y hyk
  have hDy : D y = 0 := hD.2.1 y (by omega)
  dsimp [W] at hWy
  rw [if_pos rfl, hDy] at hWy
  omega

/--
For any valid gap sequence `g` at horizon `k` (`k ≥ 2`), the buffered lower bound `W_buf (k - 1) 0`
is at most `1 + ∑ z ∈ Finset.range (k + 1), g z`.
-/
theorem validGap_W_buf_le (k : ℕ) (hk : 2 ≤ k) (g : ℕ → ℕ) (hg : IsValidGap k g) :
    W_buf (k - 1) 0 ≤ 1 + ∑ z ∈ Finset.range (k + 1), g z := by
  sorry

end Erdos1
