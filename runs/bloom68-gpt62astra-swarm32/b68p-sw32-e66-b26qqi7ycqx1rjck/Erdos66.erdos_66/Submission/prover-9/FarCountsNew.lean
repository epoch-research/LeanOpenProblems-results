import Submission.FarMasks
import Submission.FarNorm

/-! # Far-slab count with a fixed right key -/

open Finset Real
open scoped BigOperators

namespace Erdos66.Roll.FarCounts
open FarProducts

/-- The free left endpoint contributes its active mass; the fixed right key
contributes only through the union cost and the partial digit at `i`. -/
theorem newStar (c : Chart) (i n t : ℕ) (v : Key) (K : ℝ) (hK : 2 ≤ K)
    (hc : ∀ l ≤ i, Erdos66.FarLocal.Caps (c.slot l) K) (ht : 0 < t) (htr : t ≤ rad c i)
    (S : Finset ℕ) (hbound : ∀ a ∈ S, a < (2*t)*c.place i) (han : ∀ a ∈ S, a ≤ n)
    (hl : ∀ a ∈ S, c.validAt i a) (hr : ∀ a ∈ S, c.inFiber v (n-a)) :
    sat c i * (S.card : ℝ) / √((c.place i : ℝ)*t) ≤ cost c K i v.i *
      (√((c.place i : ℝ)/((c.place i : ℝ)*t)) + √(((c.place i : ℝ)*t)/c.place (i+1))) := by
  let P : ℝ := c.place i
  let M := P * (t : ℝ)
  let Q : ℝ := c.place (i+1)
  let r := root c i
  let U := starU c i v K
  let B := K * (1 + (t : ℝ)/r)
  have hcard : (S.card : ℝ) ≤ (∏ l ∈ range i, U l) * B :=
    slab c i n (2*t) S (free c i) (fixed c v) U B
      (fun l h => new_local c i l v (hc l h.le)) (partial_fixed c v i t (hc i le_rfl) htr)
      hbound han (fun a ha l _ => free_mem c (hl a ha) l)
      (fun a ha l _ => fixed_mem c (hr a ha) l)
  have hK₀ : 0 ≤ K := by linarith
  have hroot (l : ℕ) : 0 ≤ root c l := sqrt_nonneg _
  have hpre := prefix_le (c.active i) ∅ (c.active i ∪ c.active v.i) i U (root c) (root c) K
    (fun _ => starU_nn c hK₀) hroot hroot (by linarith)
    (fun l h => by simpa [on] using star_norm c i l v (hc l h.le))
  rw [inter_eq_left.mpr (active_sub_range c i), empty_inter,
    show mass (root c) ∅ = 1 by simp [mass], mul_one, sqrt_place] at hpre
  have hP : 0 < P := Nat.cast_pos.mpr (c.place_pos i)
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hr' : 0 < r := zero_lt_one.trans_le (root_one c i)
  have hB : 0 ≤ B := mul_nonneg hK₀ (add_nonneg zero_le_one (div_nonneg ht'.le hr'.le))
  have hraw : sat c i * (S.card : ℝ) ≤ cost c K i v.i * (√P * (1 + (t : ℝ)/r)) := calc
    _ ≤ sat c i * ((∏ l ∈ range i, U l) * B) := mul_le_mul_of_nonneg_left hcard (mass_nn c _)
    _ = (sat c i * ∏ l ∈ range i, U l) * B := (mul_assoc ..).symm
    _ ≤ (K ^ (c.active i ∪ c.active v.i).card * √P) * B := mul_le_mul_of_nonneg_right hpre hB
    _ = _ := by dsimp only [B, cost]; rw [pow_succ]; ring
  have hQ : Q = P * r^2 := by
    dsimp only [Q, P, r]
    rw [Chart.place_succ, Nat.cast_mul, pow_two, sq_root]
  have hnorm : √P * (1 + (t : ℝ)/r) / √M = √(P/M) + √(M/Q) := by
    simpa only [sqrt_div zero_le_one, sqrt_one, one_mul, mul_one_div] using
      (FarNorm.starNew hP ht' hr' (L := 1) zero_le_one (M := M) rfl hQ)
  calc
    _ ≤ (cost c K i v.i * (√P * (1 + (t : ℝ)/r))) / √M :=
      div_le_div_of_nonneg_right hraw (sqrt_nonneg _)
    _ = cost c K i v.i * (√(P/M) + √(M/Q)) := by rw [mul_div_assoc, hnorm]

end Erdos66.Roll.FarCounts
