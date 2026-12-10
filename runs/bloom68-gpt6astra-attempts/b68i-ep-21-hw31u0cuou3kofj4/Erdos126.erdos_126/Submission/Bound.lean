import Submission.RowBound
import Submission.Height
import Submission.Selection
import Submission.Normalization
import Submission.NumericClosure

/-!
# A polynomial bound for finite smooth-sum cliques

A signed-residue energy budget bounds the total gcd deficit from the largest
member. A small collection of anchors has small combined deficit, whereas the
relative-height lemma forces that deficit to control the primitive height.
A fixed threshold closes the two estimates without a height-dependent constant.
-/

namespace Erdos126

/-- A primitive positive set whose distinct pair sums are supported on `k` primes
has at most `256 * k^9 + 1` members. -/
theorem primitive_card_bound (A S : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hprimitive : A.gcd id = 1) :
    A.card ≤ 256 * S.card ^ 9 + 1 := by
  classical
  by_cases hkzero : S.card = 0
  · have hSE : S = ∅ := Finset.card_eq_zero.mp hkzero
    have hcard := Height.card_le_one_of_empty_support hpos (hSE ▸ hs)
    simpa only [hkzero, zero_pow (by decide : 9 ≠ 0), mul_zero, zero_add] using hcard
  have hk : 0 < S.card := Nat.pos_of_ne_zero hkzero
  by_cases hsmall : A.card ≤ S.card
  · have hp : S.card ≤ S.card ^ 9 := Nat.le_self_pow (by decide) _
    omega
  have hlarge : S.card < A.card := Nat.lt_of_not_ge hsmall
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let H := A.max' hne
  have hHA : H ∈ A := A.max'_mem hne
  have hH : ∀ a ∈ A, a ≤ H := fun a ha => A.le_max' a ha
  have hHpos : 0 < H := hpos H hHA
  have hHtwo : 2 ≤ H := by
    by_contra! hnot
    have hAc : A.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have := hH a ha
      have := hH b hb
      have := hpos a ha
      have := hpos b hb
      omega
    omega
  have hNcard : (A.erase H).card = A.card - 1 := Finset.card_erase_of_mem hHA
  have hNpos : 0 < (A.erase H).card := by omega
  have hkN : S.card ≤ (A.erase H).card := by omega
  obtain ⟨B, hBA, hHB, hBcard, hselect⟩ :=
    select_small_log_gcd_deficit hpos hHA hkN
  have hgdiv : B.gcd id ∣ H := Finset.gcd_dvd hHB
  have hgpos : 0 < B.gcd id := gcd_pos_of_nonempty_pos ⟨H, hHB⟩
    (fun a ha => hpos a (hBA ha))
  have hMpos : 0 < H / B.gcd id :=
    Nat.div_pos (Nat.le_of_dvd hHpos hgdiv) hgpos
  have hlogM : 0 ≤ Real.log ((H / B.gcd id : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hMpos)
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hHtwo)
  have hheightNat : H ≤ (H / B.gcd id) ^ (S.card ^ 2 + 1) :=
    relative_height hpos hS hs hprimitive hBA hHB hH (by omega)
  have hheight : Real.log (H : ℝ) ≤ ((S.card : ℝ) ^ 2 + 1) *
      Real.log ((H / B.gcd id : ℕ) : ℝ) := by
    have hh := Real.log_le_log (by exact_mod_cast hHpos : (0 : ℝ) < H)
      (by exact_mod_cast hheightNat : (H : ℝ) ≤
        ((H / B.gcd id : ℕ) : ℝ) ^ (S.card ^ 2 + 1))
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hh
  have hL : Real.log ((2 * H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
    have htwo : Real.log (2 : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hHtwo)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num)
      (by exact_mod_cast hHpos.ne' : (H : ℝ) ≠ 0)]
    linarith
  have hq : (0 : ℝ) < 16 * (S.card : ℝ) ^ 4 := by positivity
  have hrow := sum_log_gcd_distance_le_threshold hpos hS hs hH hHpos hHA hq
  have hsum : (∑ b ∈ A.erase H, Real.log ((max H b / Nat.gcd H b : ℕ) : ℝ)) =
      ∑ b ∈ A.erase H, Real.log ((H / Nat.gcd H b : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [max_eq_left (hH b (Finset.mem_of_mem_erase hb))]
  rw [hsum] at hrow
  have hcombined := hselect.trans (mul_le_mul_of_nonneg_left hrow
    (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card))
  have hbound : ((A.erase H).card : ℝ) ≤ 256 * (S.card : ℝ) ^ 9 :=
    numeric_cardinality_closure
      (by exact_mod_cast hk) (by exact_mod_cast hNpos) hlogH hlogM hL hheight hcombined
  have hboundNat : (A.erase H).card ≤ 256 * S.card ^ 9 := by exact_mod_cast hbound
  omega

/-- The polynomial bound for the exact off-diagonal product in the conjecture. -/
theorem card_le_primeFactors_polynomial (A : Finset ℕ) :
    A.card ≤ 256 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card) ^ 9 + 2 :=
  card_le_of_primitive_bound primitive_card_bound A

end Erdos126
