import Submission.Local
import Submission.Counting
import Submission.FactorLog

/-! The logarithmically weighted kernel sum, estimated by primes and by pairs. -/

namespace Erdos126

/-- Off the diagonal, smoothness accounts for the entire reduced sum, while
restricting to `S` can only lose prime factors from the reduced gap. -/
private theorem weighted_offDiag_nonpos (S : Finset ℕ) {H a b : ℕ}
    (hpr : ∀ q ∈ S, Nat.Prime q) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hH : redSum a b ≤ H) (hs : (redSum a b).primeFactors ⊆ S) :
    ∑ q ∈ S, kern H q a b * Real.log q ≤ 0 := by
  have hg := redGap_pos hab
  have hgs := redGap_le a b
  calc
    ∑ q ∈ S, kern H q a b * Real.log q =
        (∑ q ∈ S, ((redGap a b).factorization q : ℝ) * Real.log q) -
          ∑ q ∈ S, ((redSum a b).factorization q : ℝ) * Real.log q := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q hq => by rw [kern_offDiag (hpr q hq) ha hb hab hH, sub_mul]
    _ ≤ 0 := by
      rw [logFactors_eq S (hg.trans_le hgs) hs, sub_nonpos]
      exact (logFactors_le S hg).trans (Real.log_le_log (Nat.cast_pos.mpr hg) (Nat.cast_le.mpr hgs))

/-- Each prime's diagonal contribution is at most `log H`, since its highest
level corresponds to a power no larger than `H`. -/
private theorem weighted_diag_le (S : Finset ℕ) {H : ℕ} (hpr : ∀ q ∈ S, Nat.Prime q)
    (hH : 0 < H) (a : ℕ) :
    ∑ q ∈ S, kern H q a a * Real.log q ≤ (S.card : ℝ) * Real.log H := by
  calc
    ∑ q ∈ S, kern H q a a * Real.log q ≤ ∑ _q ∈ S, Real.log H := by
      refine Finset.sum_le_sum fun q hq => ?_
      calc
        kern H q a a * Real.log q ≤ (Nat.log q H : ℝ) * Real.log q :=
          mul_le_mul_of_nonneg_right (kern_diag_le H q a) (Real.log_natCast_nonneg q)
        _ = Real.log ((q : ℝ) ^ Nat.log q H) := (Real.log_pow _ _).symm
        _ ≤ Real.log H := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (hpr q hq).pos) _)
          (by exact_mod_cast Nat.pow_log_le_self q hH.ne')
    _ = _ := by simp

/-- A class common through level `k` forces a contribution at `p` from every
ordered pair, but only diagonal pairs can contribute positively in total. -/
theorem sieve_class (S B : Finset ℕ) {p k H e : ℕ} (hpr : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S)
    (hH : 0 < H) (he : 0 < e) (hpos : ∀ a ∈ B, 0 < a)
    (hbound : ∀ a ∈ B, ∀ b ∈ B, redSum a b ≤ H)
    (hsmooth : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (redSum a b).primeFactors ⊆ S)
    (hk0 : delta p < k) (hkH : k ≤ Nat.log p H) (hk : ∀ b ∈ B, k ≤ (redSum e b).factorization p) :
    (B.card : ℝ) * (((k - delta p : ℕ) : ℝ) * Real.log p) ≤ (S.card : ℝ) * Real.log H := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simpa only [Finset.card_empty, Nat.cast_zero, zero_mul] using
      mul_nonneg (Nat.cast_nonneg S.card) (Real.log_natCast_nonneg H)
  let c : ℝ := ((k - delta p : ℕ) : ℝ) * Real.log p
  let D : ℝ := (S.card : ℝ) * Real.log H
  let T (q : ℕ) := (∑ a ∈ B, ∑ b ∈ B, kern H q a b) * Real.log q
  have hc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    (B.card : ℝ) * (B.card * c) = ∑ _a ∈ B, ∑ _b ∈ B, c := by simp
    _ ≤ T p := by
      simp only [T, Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_right (kern_class (hpr p hp) he (hpos a ha) (hpos b hb)
          hk0 hkH (hk a ha) (hk b hb)) (Real.log_natCast_nonneg p)
    _ ≤ ∑ q ∈ S, T q := Finset.single_le_sum (f := T)
      (fun q _ => mul_nonneg (kern_total_nonneg B H q) (Real.log_natCast_nonneg q)) hp
    _ = ∑ a ∈ B, ∑ b ∈ B, ∑ q ∈ S, kern H q a b * Real.log q := by
      simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ _a ∈ B, D := by
      refine Finset.sum_le_sum fun a ha => ?_
      calc
        ∑ b ∈ B, ∑ q ∈ S, kern H q a b * Real.log q ≤
            ∑ b ∈ B, if a = b then D else 0 := by
          refine Finset.sum_le_sum fun b hb => ?_
          split_ifs with hab
          · subst b
            exact weighted_diag_le S hpr hH a
          · exact weighted_offDiag_nonpos S hpr (hpos a ha) (hpos b hb) hab
              (hbound a ha b hb) (hsmooth a ha b hb hab)
        _ = D := by simp [ha]
    _ = (B.card : ℝ) * D := by simp

end Erdos126
