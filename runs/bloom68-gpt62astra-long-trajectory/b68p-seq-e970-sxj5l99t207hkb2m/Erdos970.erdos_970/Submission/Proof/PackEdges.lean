import Submission.Proof.PackEdgePairs
import Submission.Proof.PackEdgeRows

/-! # Ordered conflicts on the sifted sites of a square-length interval

The constant in `pack_edges` is absolute. Only the threshold for `x` depends
on the fixed divisor `d`. The interval is `[a, a+x²)` in `ℤ`, with no bound
on `a` and no cover assumption. The forms `pack_edges_div` and `pack_edges_log`
simplify the estimate at the two inclusive endpoints.
-/

namespace Erdos970.Research.Brun.Pack
open Finset Filter Real

/-- Off-diagonal form of the same finite set of ordered pairs. -/
theorem conflictPairs_eq_offDiag_filter (S : Finset ℤ) :
    conflictPairs S = S.offDiag.filter (fun ij => ¬ ij.1.natAbs.Coprime ij.2.natAbs) := by
  ext ij
  simp only [conflictPairs, mem_filter, mem_product, mem_offDiag, and_assoc]

/-- Uniform ordered conflict bound, including both endpoints, on every actual
integer translate. Natural division in `x / d` rounds the lower cutoff down. -/
theorem pack_edges (d : ℕ) (hd : 0 < d) : ∀ᶠ x : ℕ in atTop,
    ∀ y : ℕ, x / d ≤ y → y ≤ x * ⌈log (x : ℝ)⌉₊ → ∀ a : ℤ,
      (conflictCount (liv (Nat.primesLE y) 1 a (x^2)) : ℝ) ≤
        2576 * (x : ℝ)^4 / ((y : ℝ) * (log x)^3) := by
  have hlog : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2*d*d), eventually_gt_atTop (1 : ℕ),
    hlog.eventually_ge_atTop 256, eventually_upper_scale] with x hx₀ hx hL hscale y hlo hhi a
  obtain ⟨hy, hxy⟩ := square_le_of_cut hd hx₀ hlo
  let P := (Nat.primesBelow (x^2)).filter (y < ·)
  let near := fun p : ℕ => (p : ℝ) ≤ (x : ℝ) * sqrt x
  let f := fun p : ℕ => ((liv (Nat.primesLE y) p a (x^2)).card : ℝ)^2
  have hcount : (conflictCount (liv (Nat.primesLE y) 1 a (x^2)) : ℝ) ≤ ∑ p ∈ P, f p := by
    dsimp only [P, f]
    exact_mod_cast conflict_count_le_rows y (x^2) a
  have hnear : (∑ p ∈ P.filter near, f p) ≤ 2560 * (x : ℝ)^4 / ((y : ℝ) * (log x)^3) :=
    small_row_sum hx hL hy hxy (by
      intro p hp
      obtain ⟨hpP, hcut⟩ := mem_filter.mp hp
      obtain ⟨hpx, hyp⟩ := mem_filter.mp hpP
      exact ⟨Nat.prime_of_mem_primesBelow hpx, hyp, hcut⟩) a
  have hfar : (∑ p ∈ P.filter (fun p => ¬ near p), f p) ≤ 16 * (x : ℝ)^4 / ((y : ℝ) * (log x)^3) :=
    large_row_sum hx (zero_lt_one.trans hy) (hscale y hhi) (by
      intro p hp
      obtain ⟨hpP, hcut⟩ := mem_filter.mp hp
      exact ⟨lt_of_not_ge hcut, (Nat.mem_primesBelow.mp (mem_filter.mp hpP).1).1⟩) a
  apply hcount.trans
  rw [← sum_filter_add_sum_filter_not P near f]
  exact (add_le_add hnear hfar).trans_eq (by ring)

/-- Real lower-scale parameter, allowing even the floor of `x / d`. -/
theorem pack_edges_real {d : ℝ} (hd : 0 < d) : ∀ᶠ x : ℕ in atTop,
    ∀ y : ℕ, ⌊(x : ℝ) / d⌋₊ ≤ y → y ≤ x * ⌈log (x : ℝ)⌉₊ → ∀ a : ℤ,
      (conflictCount (liv (Nat.primesLE y) 1 a (x^2)) : ℝ) ≤
        2576 * (x : ℝ)^4 / ((y : ℝ) * (log x)^3) := by
  filter_upwards [pack_edges ⌈d⌉₊ (Nat.ceil_pos.mpr hd)] with x h y hlo hhi a
  apply h y _ hhi a
  exact (show x / ⌈d⌉₊ ≤ ⌊(x : ℝ) / d⌋₊ by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.floor_mono (div_le_div_of_nonneg_left x.cast_nonneg hd (Nat.le_ceil _))).trans hlo

private theorem endpoint_order {x : ℕ} (d : ℕ) (hx : 1 < x) : x / d ≤ x * ⌈log (x : ℝ)⌉₊ :=
  (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_right _ (Nat.ceil_pos.mpr (log_pos (Nat.one_lt_cast.mpr hx))))

/-- Direct specialization at the integer lower endpoint. -/
theorem pack_edges_at_div (d : ℕ) (hd : 0 < d) : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    (conflictCount (liv (Nat.primesLE (x / d)) 1 a (x^2)) : ℝ) ≤
      2576 * (x : ℝ)^4 / (((x / d : ℕ) : ℝ) * (log x)^3) := by
  filter_upwards [pack_edges d hd, eventually_gt_atTop (1 : ℕ)] with x h hx
  exact h _ le_rfl (endpoint_order d hx)

/-- Direct specialization at the integer upper endpoint. -/
theorem pack_edges_at_log : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    (conflictCount (liv (Nat.primesLE (x * ⌈log (x : ℝ)⌉₊)) 1 a (x^2)) : ℝ) ≤
      2576 * (x : ℝ)^4 / (((x * ⌈log (x : ℝ)⌉₊ : ℕ) : ℝ) * (log x)^3) := by
  filter_upwards [pack_edges 1 (by decide), eventually_gt_atTop (1 : ℕ)] with x h hx
  exact h _ (endpoint_order 1 hx) le_rfl

/-- At the constant-fraction cutoff, the count is `O_d(x³ / log³ x)`. -/
theorem pack_edges_div (d : ℕ) (hd : 0 < d) : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    (conflictCount (liv (Nat.primesLE (x / d)) 1 a (x^2)) : ℝ) ≤
      5152 * (d : ℝ) * (x : ℝ)^3 / (log x)^3 := by
  filter_upwards [pack_edges_at_div d hd, eventually_ge_atTop d, eventually_gt_atTop (1 : ℕ)] with x h hdx hx a
  have hy := Nat.div_pos hdx hd
  have hxd : x ≤ (2*d) * (x / d) := calc
    x ≤ (x/d + 1) * d := ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (x/d))).le
    _ ≤ (2*(x/d)) * d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hratio : (x : ℝ) / (x/d : ℕ) ≤ 2 * (d : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hy)).mpr (by exact_mod_cast hxd)
  have hL := log_pos (Nat.one_lt_cast.mpr hx : 1 < (x : ℝ))
  calc
    _ ≤ _ := h a
    _ = (2576 * (x : ℝ)^3 / (log x)^3) * ((x : ℝ) / (x / d : ℕ)) := by ring
    _ ≤ (2576 * (x : ℝ)^3 / (log x)^3) * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by ring

/-- At the upper cutoff the ceiling supplies one more log in the denominator. -/
theorem pack_edges_log : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ,
    (conflictCount (liv (Nat.primesLE (x * ⌈log (x : ℝ)⌉₊)) 1 a (x^2)) : ℝ) ≤
      2576 * (x : ℝ)^3 / (log x)^4 := by
  filter_upwards [pack_edges_at_log, eventually_gt_atTop (1 : ℕ)] with x h hx a
  have hx' : 1 < (x : ℝ) := Nat.one_lt_cast.mpr hx
  have hx₀ := zero_lt_one.trans hx'
  have hL := log_pos hx'
  have hden : (x : ℝ) * log x ≤ ((x * ⌈log (x : ℝ)⌉₊ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hx₀.le
  calc
    _ ≤ _ := h a
    _ ≤ 2576 * (x : ℝ)^4 / (((x : ℝ) * log x) * (log x)^3) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_right hden (by positivity))
    _ = _ := by field_simp

end Erdos970.Research.Brun.Pack
