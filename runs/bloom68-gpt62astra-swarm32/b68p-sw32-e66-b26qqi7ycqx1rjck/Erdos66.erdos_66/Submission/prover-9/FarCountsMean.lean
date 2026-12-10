import Submission.FarMasks
import Submission.FarNorm

/-! # Mean bound for a far-endpoint slab

Normalize the digit counts in the full prefix first. Only the active mass
of the right endpoint at and above the partial digit remains to be bounded.
-/

open Finset Real
open scoped BigOperators

namespace Erdos66.Roll.FarCounts
open FarLocal FarProducts

/-- Absorb the partial-count constant into the single extra power of `K`.
The right endpoint's mass here includes only slots strictly below `i`. -/
private lemma mean_prefix (c : Chart) (i j n t : ℕ) (K : ℝ) (hK : 2 ≤ K)
    (hc : ∀ l ≤ i, Caps (c.slot l) K) (htr : t ≤ rad c i) (S : Finset ℕ)
    (hbound : ∀ a ∈ S, a < (2*t)*c.place i) (han : ∀ a ∈ S, a ≤ n)
    (hl : ∀ a ∈ S, c.validAt i a) (hr : ∀ a ∈ S, c.validAt j (n-a)) :
    sat c i * mass (root c) (c.active j ∩ range i) * (S.card : ℝ) ≤
      cost c K i j * (c.place i : ℝ) * (if i ∈ c.active j then √(t : ℝ) else t) := by
  let U := meanU c i j K
  let B : ℝ := if i ∈ c.active j then K * √(t : ℝ) else 2 * t
  have hcard : (S.card : ℝ) ≤ (∏ l ∈ range i, U l) * B :=
    slab c i n (2*t) S (free c i) (free c j) U B
      (fun l h => mean_local c i j l (hc l h.le)) (partial_free c j i t (hc i le_rfl) htr)
      hbound han (fun a ha l _ => free_mem c (hl a ha) l)
      (fun a ha l _ => free_mem c (hr a ha) l)
  have hK₀ : 0 ≤ K := by linarith
  have hpre := prefix_le (c.active i) (c.active j) (c.active i ∪ c.active j) i
    U (root c) (fun l => (rad c l : ℝ)) K (fun l => meanU_nn c hK₀)
    (fun l => sqrt_nonneg _) (fun l => Nat.cast_nonneg _) (by linarith)
    (fun l h => mean_norm c i j l (hc l h.le))
  rw [inter_eq_left.mpr (active_sub_range c i), ← Nat.cast_prod] at hpre
  let T : ℝ := if i ∈ c.active j then √(t : ℝ) else t
  have hB : B ≤ K * T := by
    dsimp only [B, T]
    split_ifs <;> first | exact le_rfl | exact mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg t)
  have hB₀ : 0 ≤ B := by dsimp only [B]; split <;> positivity
  calc
    _ ≤ sat c i * mass (root c) (c.active j ∩ range i) * ((∏ l ∈ range i, U l) * B) :=
      mul_le_mul_of_nonneg_left hcard (mul_nonneg (mass_nn c _) (mass_nn c _))
    _ = (sat c i * mass (root c) (c.active j ∩ range i) * ∏ l ∈ range i, U l) * B :=
      (mul_assoc ..).symm
    _ ≤ (K ^ (c.active i ∪ c.active j).card * (c.place i : ℝ)) * (K * T) :=
      mul_le_mul hpre hB hB₀ (mul_nonneg (pow_nonneg hK₀ _) (Nat.cast_nonneg _))
    _ = _ := by rw [cost, pow_succ]; ring

/-- Mean bound for two free endpoints in a slab of length `2*t*c.place i`.
The larger of the slab scale and the right endpoint's active place sets the scale
of the normalized count. -/
lemma mean (c : Chart) (i j n t : ℕ) (K : ℝ) (hK : 2 ≤ K)
    (hc : ∀ l ≤ i, Erdos66.FarLocal.Caps (c.slot l) K) (ht : 0 < t) (htr : t ≤ rad c i)
    (hn : 0 < n) (S : Finset ℕ) (hbound : ∀ a ∈ S, a < (2*t)*c.place i)
    (han : ∀ a ∈ S, a ≤ n) (hl : ∀ a ∈ S, c.validAt i a)
    (hr : ∀ a ∈ S, c.validAt j (n-a)) :
    sat c i * sat c j * (S.card : ℝ) / (√((c.place i : ℝ)*t) * √(n : ℝ)) ≤
      cost c K i j * √(max ((c.place i : ℝ)*t) (c.place (c.hi j) : ℝ) / n) := by
  let P : ℝ := c.place i
  let M := P * (t : ℝ)
  let H : ℝ := c.place (c.hi j)
  let A := cost c K i j
  let d := √M * √(n : ℝ)
  let T : ℝ := if i ∈ c.active j then √(t : ℝ) else t
  let m := mass (root c) (c.active j ∩ range i)
  have hpre : sat c i * m * (S.card : ℝ) ≤ A * P * T :=
    mean_prefix c i j n t K hK hc htr S hbound han hl hr
  have hP : 0 < P := Nat.cast_pos.mpr (c.place_pos i)
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : 0 ≤ A := pow_nonneg (by linarith : 0 ≤ K) _
  have hd : 0 ≤ d := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  -- It remains to supply the missing part of the right endpoint's active mass.
  have attach (z : ℝ) (hz : 0 ≤ z) (hm : sat c j ≤ m * z) :
      sat c i * sat c j * (S.card : ℝ) / d ≤ (P * T * z) * (A / d) := by
    calc
      _ ≤ (sat c i * (m*z) * (S.card : ℝ)) / d := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (mass_nn c _))
          (Nat.cast_nonneg _)) hd
      _ = (sat c i * m * (S.card : ℝ) * z) / d := by ring
      _ ≤ (A * P * T * z) / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpre hz) hd
      _ = _ := by ring
  have to_max (X : ℝ) (hX : X ≤ max M H) : A * √(X / n) ≤ A * √(max M H / n) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right hX hn'.le)) hA
  rcases le_or_gt (c.hi j) i with hlow | habove
  · have hC := (active_sub c j).trans (range_subset_range.mpr hlow)
    have hi : i ∉ c.active j := fun hi => (Nat.lt_irrefl i) (mem_range.mp (hC hi))
    have hm : sat c j ≤ m * 1 := by
      simp only [m, mul_one, inter_eq_left.mpr hC, sat, le_refl]
    calc
      _ ≤ M * (A / d) := by simpa only [T, if_neg hi, mul_one] using attach 1 zero_le_one hm
      _ = A * √(M / n) := FarNorm.meanLow (mul_pos hP ht') A
      _ ≤ _ := to_max M (le_max_left ..)
  · let Q : ℝ := c.place (i+1)
    let r := root c i
    have hr' : 0 < r := zero_lt_one.trans_le (root_one c i)
    have hQ : Q = P * r^2 := by
      dsimp only [Q, P, r]
      rw [Chart.place_succ, Nat.cast_mul, pow_two, sq_root]
    have htop : (t : ℝ) ≤ r^2 := by
      dsimp only [r]; rw [pow_two, sq_root]; exact_mod_cast htr
    have hH : 0 ≤ H := Nat.cast_nonneg _
    have htail : sat c j ≤ m * (on (c.active j) (root c) i * √(H / Q)) := by
      rw [← mul_assoc]
      exact mass_tail_le (rad c) (fun l => (c.slot l).pos) (active_sub c j) habove
    have hon : 0 ≤ on (c.active j) (root c) i := by
      unfold on; split <;> first | exact sqrt_nonneg _ | exact zero_le_one
    calc
      _ ≤ (P * T * (on (c.active j) (root c) i * √(H/Q))) * (A/d) :=
        attach _ (mul_nonneg hon (sqrt_nonneg _)) htail
      _ = (P * (on (c.active j) (root c) i * T) * √(H/Q)) * (A/d) := by ring
      _ ≤ A * √(H/n) := by
        by_cases hi : i ∈ c.active j
        · simpa only [T, on, if_pos hi] using (FarNorm.meanTop hP ht' hr' hH hn' rfl hQ A).le
        · simpa only [T, on, if_neg hi, one_mul] using
            FarNorm.meanAbove hP ht' hr' hH hn' rfl hQ htop hA
      _ ≤ _ := to_max H (le_max_right ..)

end Erdos66.Roll.FarCounts
