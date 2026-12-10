import Submission.ResidueAverage
import Submission.WeightTotals
import Submission.Repulsion

/-! We bound the number of heavy neighbors by comparing repulsion at one prime with
the total weight available at the other primes. -/

namespace Erdos126Aux

open Finset

/-- The number of heavy neighbors of a fixed anchor at a single prime is bounded
in terms of the number of available primes. -/
theorem neighbor_bound {B S : Finset ℕ} {a p H : ℕ} {t : ℝ} (ha : 0 < a)
    (hpos : ∀ x ∈ B, 0 < x) (hh : ∀ x ∈ B, ∀ y ∈ B, height x y ≤ H) (hH : 1 ≤ H)
    (hsub : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x + y).primeFactors ⊆ S)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (ht : 0 < t)
    (hL : Real.log (2 * (H : ℝ)) = 16 * ((S.card : ℝ) + 1) * t)
    (hw : ∀ x ∈ B, t ≤ weight p a x) : B.card ≤ 1 + 16 * (S.card + 1)^2 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  let W (q : ℕ) : ℝ := ∑ x ∈ B, ∑ y ∈ B, weight q x y
  -- Each row at p has one zero diagonal entry; every other entry is at most -t.
  have hrow (x : ℕ) (hx : x ∈ B) :
      (∑ y ∈ B, weight p x y) ≤ t - (B.card : ℝ) * t := by
    calc
      _ ≤ ∑ y ∈ B, ((if x = y then t else 0) - t) := by
        apply sum_le_sum
        intro y hy
        rcases eq_or_ne x y with rfl | hxy
        · simp
        · simpa [hxy] using
            repel (hprime p hp) ha (hpos x hx) (hpos y hy) hxy ht (hw x hx) (hw y hy)
      _ = _ := by rw [sum_sub_distrib, sum_ite_eq, if_pos hx, sum_const, nsmul_eq_mul]
  have hrep : W p ≤ (B.card : ℝ) * (t - (B.card : ℝ) * t) := by
    calc
      _ ≤ ∑ _x ∈ B, (t - (B.card : ℝ) * t) := sum_le_sum hrow
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hrest : (∑ q ∈ S.erase p, W q) ≤ ((S.erase p).card : ℝ) *
      ((B.card : ℝ) * Real.log (2 * (H : ℝ))) := by
    calc
      _ ≤ ∑ _q ∈ S.erase p, (B.card : ℝ) * Real.log (2 * (H : ℝ)) :=
        sum_le_sum fun q hq => local_sum_le (hprime q (mem_of_mem_erase hq)) hpos hh hH
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  -- Summing first over primes gives a nonnegative contribution from each pair.
  have htotal : 0 ≤ ∑ q ∈ S, W q := by
    calc
      0 ≤ ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ S, weight q x y :=
        sum_nonneg fun x hx => sum_nonneg fun y hy =>
          sum_weight_nonneg (hpos x hx) (hpos y hy) (hsub x hx y hy)
      _ = ∑ x ∈ B, ∑ q ∈ S, ∑ y ∈ B, weight q x y := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [← sum_erase_add S W hp] at htotal
  have h := htotal.trans (add_le_add hrest hrep)
  rw [hL] at h
  have hcard : (B.card : ℝ) ≤ 1 + 16 * ((S.erase p).card : ℝ) * ((S.card : ℝ) + 1) := by
    apply (mul_le_mul_iff_right₀ (mul_pos (Nat.cast_pos.mpr hB.card_pos) ht)).mp
    linarith only [h]
  calc
    B.card ≤ 1 + 16 * (S.erase p).card * (S.card + 1) := by exact_mod_cast hcard
    _ ≤ 1 + 16 * (S.card + 1) * (S.card + 1) := by
      gcongr
      exact card_erase_le.trans (Nat.le_succ S.card)
    _ = _ := by ring

end Erdos126Aux
