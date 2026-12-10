import Submission.FarMasks

/-! # Far-endpoint count with a fixed left key -/

open Finset Real
open scoped BigOperators

namespace Erdos66.Roll.FarCounts
open FarProducts

/-- The left key fixes the block above its active window. The free right endpoint's
active mass beyond that block costs at most the square root of the place ratio. -/
theorem oldStar (c : Chart) (j n : ℕ) (u : Key) (K : ℝ) (hK : 2 ≤ K)
    (hc : ∀ l ≤ u.i, Erdos66.FarLocal.Caps (c.slot l) K) (S : Finset ℕ)
    (han : ∀ a ∈ S, a ≤ n) (hl : ∀ a ∈ S, c.inFiber u a)
    (hr : ∀ a ∈ S, c.validAt j (n-a)) :
    sat c j * (S.card : ℝ) ≤ cost c K u.i j * √(c.place (max (c.hi u.i) (c.hi j)) : ℝ) := by
  let m := c.hi u.i
  let b := max m (c.hi j)
  let U := starU c j u K
  have hcap {l : ℕ} (hlm : l < m) : FarLocal.Caps (c.slot l) K :=
    hc l (hlm.le.trans (c.hhi u.i))
  have hcard : (S.card : ℝ) ≤ ∏ l ∈ range m, U l :=
    FarDigits.block_card_le (rad c) (fun l => (c.slot l).pos) (fixed c u) (free c j) m n u.top U
      (fun l hlm => old_local c j l u (hcap hlm)) S
      (fun a ha => (c.inFiber_properties (hl a ha)).2.2.1) han
      (fun a ha l _ => ⟨fixed_mem c (hl a ha) l, free_mem c (hr a ha) l⟩)
  let pref := mass (root c) (c.active j ∩ range m)
  let A := K ^ (c.active u.i ∪ c.active j).card
  have hK₁ : 1 ≤ K := by linarith
  have hroot (l : ℕ) : 0 ≤ root c l := sqrt_nonneg _
  have hpre := prefix_le (c.active j) ∅ (c.active j ∪ c.active u.i) m U (root c) (root c) K
    (fun _ => starU_nn c (zero_le_one.trans hK₁)) hroot hroot hK₁
    (fun l hlm => by simpa [on] using star_norm c j l u (hcap hlm))
  rw [empty_inter, show mass (root c) ∅ = 1 by simp [mass], mul_one, sqrt_place,
    union_comm (c.active j) (c.active u.i)] at hpre
  have hcount : pref * (S.card : ℝ) ≤ A * √(c.place m : ℝ) :=
    (mul_le_mul_of_nonneg_left hcard (mass_nn c _)).trans hpre
  let tail := √((c.place b : ℝ) / c.place m)
  have hsub : c.active j ⊆ range b :=
    (active_sub c j).trans (range_subset_range.mpr (le_max_right ..))
  have htail : sat c j ≤ pref * tail :=
    mass_suffix_le (rad c) (fun l => (c.slot l).pos) hsub (le_max_left ..)
  have hcancel : √(c.place m : ℝ) * tail = √(c.place b : ℝ) := by
    have hm : (c.place m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c.place_pos m).ne'
    dsimp only [tail]
    rw [← sqrt_mul (Nat.cast_nonneg _), ← mul_div_assoc, mul_div_cancel_left₀ _ hm]
  calc
    _ ≤ (pref * tail) * (S.card : ℝ) := mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)
    _ = (pref * (S.card : ℝ)) * tail := mul_right_comm ..
    _ ≤ (A * √(c.place m : ℝ)) * tail := mul_le_mul_of_nonneg_right hcount (sqrt_nonneg _)
    _ = A * √(c.place b : ℝ) := by rw [mul_assoc, hcancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (Nat.le_succ _)) (sqrt_nonneg _)

end Erdos66.Roll.FarCounts
