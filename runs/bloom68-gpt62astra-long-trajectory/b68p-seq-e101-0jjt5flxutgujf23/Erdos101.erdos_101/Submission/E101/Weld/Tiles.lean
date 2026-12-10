import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice tiles and their empirical color fractions

`none` means bad and `some b` means good of sign `b`. Fractions count tiles,
not distinct wire colors, and are normalized by **all** tiles in the square.
-/

namespace E101.Weld

open Finset

abbrev Tile := ℤ × ℤ
abbrev Coloring := Tile → Option Bool

/-- The closed index square `z + [-n,n]²` (not a physical square of wires). -/
def square (z : Tile) (n : ℕ) : Finset Tile :=
  Icc (z.1 - n) (z.1 + n) ×ˢ Icc (z.2 - n) (z.2 + n)

theorem mem_square {u z : Tile} {n : ℕ} : u ∈ square z n ↔
    (z.1 - n ≤ u.1 ∧ u.1 ≤ z.1 + n) ∧ (z.2 - n ≤ u.2 ∧ u.2 ≤ z.2 + n) := by
  simp only [square, mem_product, mem_Icc]

@[simp] theorem square_zero (z : Tile) : square z 0 = {z} := by
  rcases z with ⟨x, y⟩
  simp [square]

@[simp] theorem card_square (z : Tile) (n : ℕ) : (square z n).card = (2*n + 1)^2 := by
  have side (x : ℤ) : (Icc (x - n) (x + n)).card = 2*n + 1 := by
    rw [Int.card_Icc]; omega
  rw [square, card_product, side, side, pow_two]

theorem card_square_pos (z : Tile) (n : ℕ) : 0 < (square z n).card := by
  rw [card_square]; positivity

theorem square_mono (z : Tile) {m n : ℕ} (hmn : m ≤ n) : square z m ⊆ square z n := by
  intro u hu
  rw [mem_square] at hu ⊢
  omega

/-- All four quadrants together cost a factor at most four on doubling,
including the boundary of the discrete square. -/
theorem card_square_double_le (z : Tile) (n : ℕ) :
    (square z (2*n)).card ≤ 4 * (square z n).card := by
  simp only [card_square]; ring_nf; omega

/-- Number of tiles of a *specified* label (including `none`) in the test square. -/
def count (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) : ℕ :=
  ((square z n).filter (fun u => c u = a)).card

noncomputable def fraction (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) : ℝ :=
  (count c z n a : ℝ) / (square z n).card

@[simp] theorem fraction_zero (c : Coloring) (z : Tile) (a : Option Bool) :
    fraction c z 0 a = if c z = a then 1 else 0 := by
  by_cases h : c z = a <;> simp [fraction, count, filter_singleton, h]

theorem fraction_nonneg (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) :
    0 ≤ fraction c z n a := by unfold fraction; positivity

theorem fraction_mul_card (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) :
    fraction c z n a * (square z n).card = count c z n a := by
  apply div_mul_cancel₀
  exact_mod_cast (card_square_pos z n).ne'

theorem count_mono (c : Coloring) (z : Tile) (a : Option Bool) {m n : ℕ} (hmn : m ≤ n) :
    count c z m a ≤ count c z n a :=
  card_le_card (filter_subset_filter _ (square_mono z hmn))

/-- Quantitative dilution by going to a larger index square. -/
theorem fraction_le_dilution (c : Coloring) (z : Tile) (a : Option Bool) {m n K : ℕ}
    (hmn : m ≤ n) (hK : (square z n).card ≤ K * (square z m).card) :
    fraction c z m a ≤ K * fraction c z n a := by
  have hpos : (0 : ℝ) < (square z m).card := by exact_mod_cast card_square_pos z m
  have hsize : ((square z n).card : ℝ) ≤ K * (square z m).card := by exact_mod_cast hK
  apply (le_of_mul_le_mul_right · hpos)
  calc
    fraction c z m a * (square z m).card = count c z m a := fraction_mul_card ..
    _ ≤ (count c z n a : ℝ) := by exact_mod_cast count_mono c z a hmn
    _ = fraction c z n a * (square z n).card := (fraction_mul_card ..).symm
    _ ≤ fraction c z n a * (K * (square z m).card) :=
      mul_le_mul_of_nonneg_left hsize (fraction_nonneg ..)
    _ = K * fraction c z n a * (square z m).card := by ring

theorem count_partition (c : Coloring) (z : Tile) (n : ℕ) :
    count c z n (some true) + count c z n (some false) + count c z n none =
      (square z n).card := by
  unfold count
  generalize square z n = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    have hf (a : Option Bool) : u ∉ s.filter (fun x => c x = a) :=
      fun h => hu (mem_filter.mp h).1
    cases h : c u with
    | none => simp [filter_insert, h, hf, hu]; omega
    | some b => cases b <;> simp [filter_insert, h, hf, hu] <;> omega

theorem fraction_partition (c : Coloring) (z : Tile) (n : ℕ) :
    fraction c z n (some true) + fraction c z n (some false) + fraction c z n none = 1 := by
  have hpos : (0 : ℝ) < (square z n).card := by exact_mod_cast card_square_pos z n
  rw [fraction, fraction, fraction, ← add_div, ← add_div, div_eq_iff hpos.ne', one_mul]
  exact_mod_cast count_partition c z n

end E101.Weld
