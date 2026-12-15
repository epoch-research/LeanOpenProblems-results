import Submission.Moment
import Submission.Phase

/-!
# Mass of large rough conductors

On a logarithmic bin the moment estimate bounds the number of possible
conductors, while roughness and the lower endpoint bound each divisor weight.
-/

namespace Erdos1057

open Finset
open scoped ArithmeticFunction.Omega

/-- The size bound pays for `k` powers of `n` when there are at most `k`
prime factors; otherwise roughness pays for them. -/
private lemma large_mass_weight {n d k f : ℕ} (hn : 0 < n)
    (hr : Rough (n ^ (d + 1)) f) (hf : n ^ ((d + 1) * k) ≤ f) :
    divWeight (n ^ d) f * (n : ℝ) ^ k ≤ 1 := by
  have h : (n ^ d) ^ Ω f * n ^ k ≤ f := by
    rw [← pow_mul, ← pow_add]
    rcases le_total (Ω f) k with h | h
    · refine (Nat.pow_le_pow_right hn ?_).trans hf
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h) le_rfl
    · have hb := hr.pow_cardFactors_le
      rw [← pow_mul] at hb
      refine (Nat.pow_le_pow_right hn ?_).trans hb
      rw [Nat.succ_mul]
      exact Nat.add_le_add le_rfl h
  rw [divWeight, div_mul_eq_mul_div, div_le_one (Nat.cast_pos.mpr hr.pos)]
  exact_mod_cast h

/-- Absorb the factor `2` into the `t`th power, then use `t ≤ 8 n^(a+5)`
and `N ≥ n^((u-4)*w)` to bound the cost per copy of the moment. -/
private lemma large_mass_count {a n u w t N B : ℕ} (hn : 64 ≤ n) (hw : 1 ≤ w)
    (ht : 0 < t) (ht' : t ≤ 8 * n ^ (a + 5)) (hN : n ^ ((u - 4) * w) ≤ N)
    (hm : B * N ^ t ≤ 2 * (4 * n ^ (u * w) * t) ^ t) : B ≤ n ^ ((a + 16) * w * t) := by
  have hn0 : 0 < n := by omega
  have hN0 : 0 < N := (Nat.pow_pos hn0).trans_le hN
  have hbase : 2 * (4 * n ^ (u * w) * t) ≤ n ^ ((a + 16) * w) * N := by
    calc
      _ ≤ 2 * (4 * n ^ (u * w) * (8 * n ^ (a + 5))) := by gcongr
      _ = 64 * n ^ (u * w) * n ^ (a + 5) := by ring
      _ ≤ n * n ^ (u * w) * n ^ (a + 5) := by gcongr
      _ = n ^ (u * w + 1 + (a + 5)) := by rw [← pow_succ', ← pow_add]
      _ ≤ n ^ ((a + 16) * w + (u - 4) * w) := by
        refine Nat.pow_le_pow_right hn0 ?_
        rw [Nat.add_assoc, ← Nat.add_mul]
        calc
          _ ≤ u * w + (1 + (a + 5)) * w := Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ hw)
          _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right w (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ hN
  refine Nat.le_of_mul_le_mul_right (hm.trans ?_) (Nat.pow_pos hN0)
  calc
    _ ≤ 2 ^ t * (4 * n ^ (u * w) * t) ^ t := Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' _)
    _ = (2 * (4 * n ^ (u * w) * t)) ^ t := (mul_pow ..).symm
    _ ≤ (n ^ ((a + 16) * w) * N) ^ t := Nat.pow_le_pow_left hbase _
    _ = _ := by rw [mul_pow, ← pow_mul]

/-- The moment of order `8*j` reaches the upper endpoint of bin `j`,
including the period cost from `L`. -/
private lemma large_mass_bin_card {a n u w L H j : ℕ} (hn : 64 ≤ n) (hL : 0 < L)
    (hH : 2 ≤ H) (hu : H ≤ u) (hw : 1 ≤ w) (hL' : L ≤ n ^ (2 * w * j))
    (hj : 0 < j) (hj' : j ≤ n ^ (a + 5)) (P B : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n ^ (u * w)) (hN : n ^ ((u - 4) * w) ≤ P.card)
    (hB : ∀ f ∈ B, 0 < f ∧ f ≤ n ^ (H * w * (j + 1)) ∧ f.Coprime L ∧ NearPhase P L f (1 / 2)) :
    B.card ≤ n ^ ((a + 16) * w * (8 * j)) := by
  have hn0 : 0 < n := by omega
  have hsize : L ^ 2 * (n ^ (H * w * (j + 1))) ^ 3 ≤ (n ^ (u * w)) ^ (8 * j) := by
    have h₁ : L ≤ (n ^ (u * w)) ^ j := by
      rw [← pow_mul]
      exact hL'.trans (Nat.pow_le_pow_right hn0
        (Nat.mul_le_mul_right j (Nat.mul_le_mul_right w (hH.trans hu))))
    have h₂ : n ^ (H * w * (j + 1)) ≤ (n ^ (u * w)) ^ (2 * j) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hn0 (Nat.mul_le_mul (Nat.mul_le_mul_right w hu) (by omega))
    calc
      _ ≤ ((n ^ (u * w)) ^ j) ^ 2 * ((n ^ (u * w)) ^ (2 * j)) ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₂ _)
      _ = _ := by
        rw [← pow_mul (n ^ (u * w)), ← pow_mul (n ^ (u * w)), ← pow_add,
          show j * 2 + 2 * j * 3 = 8 * j by omega]
  have hP0 : P.Nonempty := card_pos.mp ((Nat.pow_pos hn0).trans_le hN)
  have hm := conductor_moment hL (by positivity) (by positivity) (by positivity) hsize
    P B hP0 hP fun f hf ↦ by
      obtain ⟨hf₀, hfU, hcop, hnear⟩ := hB f hf
      exact ⟨hf₀, hfU, hcop, NearPhase.large hL hf₀ hnear⟩
  refine large_mass_count hn hw (by positivity) (Nat.mul_le_mul_left _ hj') hN ?_
  exact_mod_cast hm

/-- The exponent left over after paying for the cardinality of one bin
also covers the number of bins. -/
private lemma large_mass_bin {a n u w L K j : ℕ} (hn : 64 ≤ n) (hL : 0 < L)
    (hu : 10 * (a + 16) * (a + 3) ≤ u) (hw : 1 ≤ w) (hL' : L ≤ n ^ K) (hK : 0 < K / w)
    (hj : K / w ≤ j) (hj' : j ≤ n ^ (a + 5)) (P B : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n ^ (u * w)) (hN : n ^ ((u - 4) * w) ≤ P.card)
    (hB : ∀ f ∈ B, n ^ (10 * (a + 16) * (a + 3) * w * j) ≤ f ∧
      f ≤ n ^ (10 * (a + 16) * (a + 3) * w * (j + 1)) ∧ Rough (n ^ (a + 3)) f ∧
      f.Coprime L ∧ NearPhase P L f (1 / 2)) :
    (∑ f ∈ B, divWeight (n ^ (a + 2)) f) * (n : ℝ) ^ (K + (a + 5)) ≤ 1 := by
  have hn0 : 0 < n := by omega
  have hj0 := hK.trans_le hj
  have hKj : K ≤ 2 * w * j := by
    calc
      K ≤ w * (K / w + 1) := (Nat.lt_mul_div_succ K hw).le
      _ ≤ w * (2 * j) := Nat.mul_le_mul_left w (by omega)
      _ = _ := by ring
  have hc := large_mass_bin_card hn hL (by nlinarith) hu hw
    (hL'.trans (Nat.pow_le_pow_right hn0 hKj)) hj0 hj' P B hP hN fun f hf ↦ by
      obtain ⟨-, hupper, hr, hcop, hnear⟩ := hB f hf
      exact ⟨hr.pos, hupper, hcop, hnear⟩
  have hgap : (a + 3) * (K + (a + 5) + (a + 16) * w * (8 * j)) ≤
      10 * (a + 16) * (a + 3) * w * j := by
    have h₁ : K ≤ (a + 16) * w * j :=
      hKj.trans (Nat.mul_le_mul_right j (Nat.mul_le_mul_right w (by omega)))
    have h₂ : a + 5 ≤ (a + 16) * w * j :=
      ((show a + 5 ≤ a + 16 by omega).trans (Nat.le_mul_of_pos_right _ hw)).trans
        (Nat.le_mul_of_pos_right _ hj0)
    calc
      _ ≤ (a + 3) * ((a + 16) * w * j + (a + 16) * w * j + (a + 16) * w * (8 * j)) := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ (show 0 < (n : ℝ) ^ ((a + 16) * w * (8 * j)) by positivity)).mp
  rw [one_mul, mul_assoc, ← pow_add, sum_mul]
  calc
    _ ≤ ∑ _f ∈ B, (1 : ℝ) := by
      refine sum_le_sum fun f hf ↦ ?_
      obtain ⟨hlo, -, hr, -⟩ := hB f hf
      exact large_mass_weight (d := a + 2) hn0 hr ((Nat.pow_le_pow_right hn0 hgap).trans hlo)
    _ = (B.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

/-- Large rough conductors admitting near phases have small total divisor weight
when the prime scale and the deficit in the prime count both grow with `w`. -/
theorem window_large_mass {a n u w L : ℕ} (hn : 64 ≤ n) (hL : 0 < L)
    (hu : 10 * (a + 16) * (a + 3) ≤ u) (hw : 1 ≤ w) (hw' : w ≤ n ^ (a + 1))
    (hL' : L ≤ n ^ (n ^ (a + 1))) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n ^ (u * w)) (hN : n ^ ((u - 4) * w) ≤ P.card)
    (hS : ∀ f ∈ S, n ^ (10 * (a + 16) * (a + 3) * n ^ (a + 1)) ≤ f ∧
      f ≤ n ^ (n ^ (a + 5)) ∧ Rough (n ^ (a + 3)) f ∧ f.Coprime L ∧ NearPhase P L f (1 / 2)) :
    (∑ f ∈ S, divWeight (n ^ (a + 2)) f) * (n : ℝ) ^ (n ^ (a + 1)) ≤ 1 := by
  let H := 10 * (a + 16) * (a + 3)
  let K := n ^ (a + 1)
  let J := n ^ (a + 5)
  have hn0 : 0 < n := by omega
  -- The first bin is positive, and every index from it on satisfies K < w * (j + 1).
  have hK : 0 < K / w := Nat.div_pos hw' hw
  have hHw : 0 < H * w := by unfold H; positivity
  have hbase : 1 < n ^ (H * w) := Nat.one_lt_pow hHw.ne' (by omega)
  let bin := Nat.log (n ^ (H * w))
  have hcover : ∀ f ∈ S, bin f ∈ Icc (K / w) J := by
    intro f hf
    obtain ⟨hlo, hhi, -⟩ := hS f hf
    refine mem_Icc.mpr ⟨Nat.le_log_of_pow_le hbase ?_, ?_⟩
    · rw [← pow_mul, mul_assoc H]
      exact (Nat.pow_le_pow_right hn0 (Nat.mul_le_mul_left H (Nat.mul_div_le K w))).trans hlo
    · calc
        bin f ≤ Nat.log (n ^ (H * w)) ((n ^ (H * w)) ^ J) :=
          Nat.log_mono_right (hhi.trans (Nat.pow_le_pow_left (Nat.le_self_pow hHw.ne' n) _))
        _ = J := Nat.log_pow hbase _
  have hnum : (Icc (K / w) J).card ≤ J := by rw [Nat.card_Icc]; omega
  apply (mul_le_mul_iff_left₀ (show 0 < (n : ℝ) ^ (a + 5) by positivity)).mp
  rw [one_mul, mul_assoc, ← pow_add, ← sum_fiberwise_of_maps_to hcover, sum_mul]
  calc
    _ ≤ ∑ _j ∈ Icc (K / w) J, (1 : ℝ) := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨hjK, hjJ⟩ := mem_Icc.mp hj
      refine large_mass_bin hn hL hu hw hL' hK hjK hjJ P _ hP hN ?_
      intro f hf
      obtain ⟨hfS, he⟩ := mem_filter.mp hf
      obtain ⟨-, -, hr, hcop, hnear⟩ := hS f hfS
      refine ⟨?_, ?_, hr, hcop, hnear⟩
      · rw [← he, pow_mul]
        exact Nat.pow_log_le_self _ hr.pos.ne'
      · rw [← he, pow_mul]
        exact (Nat.lt_pow_succ_log_self hbase f).le
    _ = ((Icc (K / w) J).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hnum

/-- The total divisor weight of large rough conductors admitting near phases
on a large set of primes is at most `n^(-n^(a+1))`. -/
theorem large_mass {a n u L : ℕ} (hn : 64 ≤ n) (hL : 0 < L)
    (hu : 10 * (a + 16) * (a + 3) ≤ u) (hL' : L ≤ n ^ (n ^ (a + 1)))
    (P S : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n ^ u) (hN : n ^ (u - 4) ≤ P.card)
    (hS : ∀ f ∈ S, n ^ (10 * (a + 16) * (a + 3) * n ^ (a + 1)) ≤ f ∧
      f ≤ n ^ (n ^ (a + 5)) ∧ Rough (n ^ (a + 3)) f ∧ f.Coprime L ∧ NearPhase P L f (1 / 2)) :
    (∑ f ∈ S, divWeight (n ^ (a + 2)) f) * (n : ℝ) ^ (n ^ (a + 1)) ≤ 1 := by
  refine window_large_mass (w := 1) hn hL hu le_rfl (Nat.pow_pos (by omega)) hL' P S ?_ ?_ hS
  · simpa only [mul_one] using hP
  · simpa only [mul_one] using hN

end Erdos1057
