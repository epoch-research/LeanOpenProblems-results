import Submission.Proof.SharpSquare
import Submission.Proof.SharpCost
import Submission.Proof.SharpMass

/-! # An interval upper sieve with a common parameter for all rows

The error is additive in `X`, regardless of how short the interval of row
indices is. Using the same `X` on many rows keeps the main terms proportional
to their reciprocal primes; the boundary costs depend only on the row count.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

/-- At quadratic weight level `Q`, the diagonal has size at least `log (Q+1)`
and the boundary coefficient is at most `8Q` before squaring. -/
theorem level_cap {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {Q : ℕ} (hQ : 0 < Q)
    (hfull : Nat.primesLE Q ⊆ s) {d : ℕ} (hd : 0 < d) (hc : ∀ p ∈ s, d.Coprime p)
    (a : ℤ) (m : ℕ) :
    ((liv s d a m).card : ℝ) ≤ ((m:ℝ)/d) / Real.log ((Q:ℝ)+1) +
      64*(Q:ℝ)^2 / (Real.log ((Q:ℝ)+1))^2 := by
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < Real.log ((Q:ℝ)+1) := Real.log_pos (by linarith only [hQpos])
  have hG := log_le_mass hs hfull
  have hGp := hl.trans_le hG
  have hcpos : 0 ≤ cost s Q := by
    unfold cost
    refine sum_nonneg fun A hA => mul_nonneg (wt_pos (fun p hp => hs p ((mem_family.mp hA).1 hp))).le ?_
    exact prod_nonneg fun p _ => by positivity
  have hE := pow_le_pow_left₀ hcpos (cost_le hs Q) 2
  calc
    _ ≤ ((m:ℝ)/d * mass s Q + (cost s Q)^2) / (mass s Q)^2 :=
      (le_div_iff₀ (sq_pos_of_pos hGp)).mpr (row_square hs Q d hd hc a m)
    _ = ((m:ℝ)/d)/mass s Q + (cost s Q)^2/(mass s Q)^2 := by
      rw [add_div]; congr 1; field_simp
    _ ≤ ((m:ℝ)/d)/Real.log ((Q:ℝ)+1) + (8*(Q:ℝ))^2 / (Real.log ((Q:ℝ)+1))^2 := by
      apply add_le_add (div_le_div_of_nonneg_left (by positivity) hl hG)
      exact (div_le_div_of_nonneg_right hE (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le hG 2))
    _ = _ := by ring

/-- A sharp uniform leading coefficient `2` even when `m/d` differs from the
chosen scale `X`. Only primes through the integer part of `√X` are required. -/
theorem sharp_row_cap {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {X : ℝ} (hX : 1 < X)
    (hfull : Nat.primesLE ⌊Real.sqrt X⌋₊ ⊆ s) {d : ℕ} (hd : 0 < d) (hc : ∀ p ∈ s, d.Coprime p)
    (a : ℤ) (m : ℕ) :
    ((liv s d a m).card : ℝ) ≤ 2*((m:ℝ)/d)/Real.log X + 256*X/(Real.log X)^2 := by
  let Q := ⌊Real.sqrt X⌋₊
  have hXp := zero_lt_one.trans hX
  have hL := Real.log_pos hX
  have hsqrt : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hQ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr hsqrt
  have hG : Real.log X / 2 ≤ Real.log ((Q:ℝ)+1) := by
    rw [← Real.log_sqrt hXp.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hXp) (Nat.lt_floor_add_one _).le
  have hQQ : (Q:ℝ)^2 ≤ X := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
    (Real.sq_sqrt hXp.le)
  apply (level_cap hs hQ hfull hd hc a m).trans
  calc
    _ ≤ ((m:ℝ)/d)/(Real.log X / 2) + 64*X/(Real.log X / 2)^2 := by
      apply add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hG)
      calc
        _ ≤ 64*X/(Real.log ((Q:ℝ)+1))^2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQQ (by norm_num)) (sq_nonneg _)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hG 2)
    _ = _ := by ring

end Erdos970.Research.Brun.Sharp
