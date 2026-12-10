import Submission.Proof.RectRun17
import Submission.Proof.PivotClock13

/-! Geometry of the canonical dense key at the fiscal grid clock. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RectRun17
open Filter Finset ShelfFiscal17 Box21

/-- Uniform arm and graph bounds for the same key used by `pack`. -/
theorem feasible {g : ℕ} (hg : 0 < g) (T : ℕ) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ H : ℕ in atTop, ∀ (W : ℕ) (bad : Finset Box21.Pair) (α : ℝ) (t : Box21.Key),
      Box21.Dense bad H.sqrt (Box21.depth (gridW g H) T) (Box21.avoids W.primesLE) α t →
      H ≤ (2^t.2.1)^4 ∧ H ≤ (2^t.2.2)^4 ∧ graphN t ≤ H^4 ∧
      (H : ℝ)^(2/5 : ℝ) ≤ (2^t.2.1 : ℕ) ∧ (H : ℝ)^(2/5 : ℝ) ≤ (2^t.2.2 : ℕ) ∧
      (graphN t : ℝ) ≤ (H : ℝ)^(1+τ) := by
  have hs : Small (gridW g) := w_small.mono (Eventually.of_forall (gridW_le hg))
  have clock := PivotClock13.eventually_geometry (w := gridW g) hs (small_const 1) T
    (k := 2/5) (by norm_num) (by norm_num) (lt_min zero_lt_one ht)
  filter_upwards [clock, (grid_tends hg).eventually_gt_atTop 0, eventually_ge_atTop 1]
    with H geo hw hH W bad α t den
  have hR : 0 < H.sqrt := Nat.sqrt_pos.mpr hH
  have ij := mem_product.mp (mem_product.mp den.index).2
  have top := Nat.pow_log_le_self 2 hR.ne'
  obtain ⟨hgcd, hA, hD⟩ := den.macro hw
  obtain ⟨a, d, _, n⟩ := geo (2^t.2.1) (2^t.2.2) t.1 (by
    rw [mul_comm 2 ((2*gridW g H)^T), mul_min]; exact le_min hA.le hD.le)
    ((loc ij.1).1.trans top) ((loc ij.2).1.trans top) hgcd
  change (graphN t : ℝ) ≤ (H : ℝ)^(1 + min 1 τ) at n
  have one : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have arm4 {s : ℕ} (h : (H : ℝ)^(2/5 : ℝ) ≤ s) : H ≤ s^4 := by
    have q := (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (4 : ℝ)⁻¹ ≤ 2/5)).trans h
    have z := (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg H) (Nat.cast_nonneg s)
      (by norm_num : (0 : ℝ) < 4)).mp q
    exact_mod_cast z.trans_eq (Real.rpow_ofNat (s : ℝ) 4)
  have n4 := n.trans (Real.rpow_le_rpow_of_exponent_le one
    (show 1 + min 1 τ ≤ (4 : ℝ) by linarith [min_le_left (1 : ℝ) τ]))
  exact ⟨arm4 a, arm4 d, by exact_mod_cast n4.trans_eq (Real.rpow_ofNat (H : ℝ) 4), a, d,
    n.trans (Real.rpow_le_rpow_of_exponent_le one (add_le_add_right (min_le_right 1 τ) 1))⟩

end Erdos970.RectRun17
