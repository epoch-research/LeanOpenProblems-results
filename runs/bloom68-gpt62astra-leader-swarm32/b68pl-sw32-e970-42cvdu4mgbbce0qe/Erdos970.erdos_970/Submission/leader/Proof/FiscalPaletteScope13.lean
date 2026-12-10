import Submission.Proof.RectRun17

/-! The size input for a common hitting palette, on the very same reduced
dense edges used by the fiscal extractor. This is not a palette selector. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.FiscalPaletteScope13
open Finset Filter Box21 ShelfFiscal17

lemma edge_count {bad : Finset Pair} {R J : ℕ} {P : ℕ → Prop} {α : ℝ} {t : Box21.Key}
    (hR : 0 < R) (den : Dense bad R J P α t) : (edges bad t).card ≤ R^2 := by
  classical
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_product.mp den.index).2
  have hbound {i : ℕ} (h : i ∈ inds R J) : (arm P i).card ≤ R := calc
    _ ≤ (Ico (2^i) (2*2^i)).card := card_le_card (filter_subset ..)
    _ = 2^i := dyad_card i
    _ ≤ R := (loc h).1.trans (Nat.pow_log_le_self _ hR.ne')
  have bound := card_le_card den.natural
  rw [card_product] at bound
  simpa only [pow_two] using bound.trans (Nat.mul_le_mul (hbound hi) (hbound hj))

/-- No signed-origin price, lower density, or original-modulus bound is required. -/
theorem eventually_edges {g : ℕ} (hg : 0 < g) : ∀ᶠ H : ℕ in atTop,
    ∀ (bad : Finset Pair) (J : ℕ) (P : ℕ → Prop) (α : ℝ) (t : Box21.Key),
      Dense bad H.sqrt J P α t → ((edges bad t).card : ℝ) < Real.exp ((gridW g H : ℝ)^3) := by
  filter_upwards [log_outer_grid hg,(grid_tends hg).eventually_ge_atTop 2,eventually_ge_atTop 1]
    with H hlog hw hH bad J P α t den
  have hn := (edge_count (Nat.sqrt_pos.mpr hH) den).trans (Nat.sqrt_le' H)
  have hgt : 1 < (gridW g H : ℝ) := by exact_mod_cast (by omega : 1 < gridW g H)
  have hlt : (gridW g H : ℝ)^2 < (gridW g H : ℝ)^3 := calc
    _ = (gridW g H : ℝ)^2 * 1 := (mul_one _).symm
    _ < (gridW g H : ℝ)^2 * gridW g H := mul_lt_mul_of_pos_left hgt (by positivity)
    _ = _ := (pow_succ (gridW g H : ℝ) 2).symm
  have hh : 0 < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  exact (show ((edges bad t).card : ℝ) ≤ H by exact_mod_cast hn).trans_lt
    ((Real.log_lt_iff_lt_exp hh).mp (hlog.trans_lt hlt))

end Erdos970.FiscalPaletteScope13
