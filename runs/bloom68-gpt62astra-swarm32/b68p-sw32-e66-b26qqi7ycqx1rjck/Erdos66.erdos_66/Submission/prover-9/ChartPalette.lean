import Submission.TileData
import Submission.ChartCoarse

/-! # The whole-label palette of a buffered tile

A successful physical label packs one refined tag and two base-`s` guards.
The palette may be empty: the bounds below do not assume `Tile.Good` or `0 < H`.
-/

namespace Erdos66.Roll
open Finset

namespace Tile
variable (t : Tile)

/-- All codes available for the physical key label (not the set of physical digits). -/
def keyPalette : Finset ℕ := range (t.H * t.s ^ 2)

@[simp] theorem card_keyPalette : t.keyPalette.card = t.H * t.s ^ 2 := card_range _

theorem mem_keyPalette_of_wholeTag {d z : ℕ} (hz : t.wholeTag d = some z) : z ∈ t.keyPalette := by
  unfold wholeTag at hz
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hz
  have step {a b x : ℕ} (hab : a < b) (hx : x < t.s) : a * t.s + x < b * t.s := calc
    _ < a * t.s + t.s := Nat.add_lt_add_left hx _
    _ = (a+1) * t.s := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hab
  have hx : t.guardX d < t.s := Nat.mod_lt _ t.spos
  have hy : t.guardY d < t.s := Nat.mod_lt _ t.spos
  apply mem_range.mpr
  simpa only [packLabel, pow_two, Nat.mul_assoc] using step (step (t.tag_lt _ _ hl) hx) hy

theorem card_keyPalette_add_one_le : t.keyPalette.card + 1 ≤ (t.H+1) * t.s ^ 2 := by
  rw [card_keyPalette, Nat.succ_mul]
  exact Nat.add_le_add_left (pow_pos t.spos 2) _

theorem log_keyPalette_add_one_le :
    Real.log (t.keyPalette.card + 1 : ℕ) ≤ Real.log (t.H + 1 : ℕ) + 2 * Real.log t.s := by
  calc
    _ ≤ Real.log ((t.H+1) * t.s ^ 2 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast t.card_keyPalette_add_one_le)
    _ = _ := by
      have hs : (t.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.spos.ne'
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (pow_ne_zero _ hs), Real.log_pow]
      norm_num

/-- Raw `log(H*s²)` budgets can also pay for the extra code: `H*s²` is zero or at least two. -/
theorem log_keyPalette_add_one_le_twice :
    Real.log (t.keyPalette.card + 1 : ℕ) ≤ 2 * Real.log (t.H * t.s ^ 2 : ℕ) := by
  rw [card_keyPalette]
  by_cases hH : t.H = 0
  · simp [hH]
  · let n := t.H * t.s ^ 2
    change Real.log (n+1 : ℕ) ≤ 2 * Real.log n
    have hn : 2 ≤ n := calc
      2 ≤ t.s ^ 2 := by rw [pow_two]; exact t.hs.trans (Nat.le_mul_of_pos_right _ t.spos)
      _ ≤ n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hH)
    have hsq : n+1 ≤ n^2 := calc
      _ ≤ n+n := Nat.add_le_add_left (by omega) _
      _ = n*2 := (Nat.mul_two n).symm
      _ ≤ n*n := Nat.mul_le_mul_left n hn
      _ = n^2 := (sq n).symm
    calc
      _ ≤ Real.log (n^2 : ℕ) := Real.log_le_log (by positivity) (by exact_mod_cast hsq)
      _ = _ := by rw [Nat.cast_pow, Real.log_pow]; norm_num

end Tile

namespace Chart
variable (c : Chart)

theorem covers_keyPalette (t : ℕ → Tile) (hslot : ∀ j, c.slot j = (t j).toSlot) :
    c.Covers (fun j => (t j).keyPalette) := by
  intro j d z _ hz
  rw [hslot j] at hz
  exact (t j).mem_keyPalette_of_wholeTag hz

/-- A zero factor makes the product cost zero, whose real logarithm is zero.
Otherwise the displayed inequality is an equality. -/
theorem log_labelCost_le_sum_log_card (B : ℕ → Finset ℕ) (i : ℕ) :
    Real.log (c.labelCost B i) ≤ ∑ j ∈ c.active i, Real.log (B j).card := by
  by_cases h : c.labelCost B i = 0
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  · unfold labelCost at h ⊢
    rw [Nat.cast_prod]
    exact (Real.log_prod fun j hj => Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mp h j hj)).le

theorem log_labelCost_le_sum_log_card_add_one (B : ℕ → Finset ℕ) (i : ℕ) :
    Real.log (c.labelCost B i) ≤ ∑ j ∈ c.active i, Real.log ((B j).card + 1 : ℕ) := by
  refine (c.log_labelCost_le_sum_log_card B i).trans <| sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos (B j).card with h | h
  · simp [h]
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.le_succ (B j).card)

theorem sum_log_keyPalette_add_one_le (t : ℕ → Tile) (i : ℕ) :
    ∑ j ∈ c.active i, Real.log ((t j).keyPalette.card + 1 : ℕ) ≤
      ∑ j ∈ c.active i, (Real.log ((t j).H + 1 : ℕ) + 2 * Real.log (t j).s) :=
  sum_le_sum fun j _ => (t j).log_keyPalette_add_one_le

theorem log_labelCost_keyPalette_le (t : ℕ → Tile) (i : ℕ) :
    Real.log (c.labelCost (fun j => (t j).keyPalette) i) ≤
      ∑ j ∈ c.active i, (Real.log ((t j).H + 1 : ℕ) + 2 * Real.log (t j).s) :=
  (c.log_labelCost_le_sum_log_card_add_one _ i).trans (c.sum_log_keyPalette_add_one_le t i)

theorem log_labelCost_keyPalette_le_raw (t : ℕ → Tile) (i : ℕ) :
    Real.log (c.labelCost (fun j => (t j).keyPalette) i) ≤
      ∑ j ∈ c.active i, Real.log ((t j).H * (t j).s ^ 2 : ℕ) := by
  simpa only [Tile.card_keyPalette] using c.log_labelCost_le_sum_log_card (fun j => (t j).keyPalette) i

theorem sum_log_keyPalette_add_one_le_twice (t : ℕ → Tile) (i : ℕ) :
    ∑ j ∈ c.active i, Real.log ((t j).keyPalette.card + 1 : ℕ) ≤
      2 * ∑ j ∈ c.active i, Real.log ((t j).H * (t j).s ^ 2 : ℕ) := by
  rw [mul_sum]
  exact sum_le_sum fun j _ => (t j).log_keyPalette_add_one_le_twice

end Chart
end Erdos66.Roll
