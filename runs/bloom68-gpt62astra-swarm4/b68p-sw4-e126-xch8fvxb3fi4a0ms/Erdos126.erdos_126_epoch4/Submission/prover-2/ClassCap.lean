import Submission.Collision
import Submission.LocalCap
import Submission.Weights

/-! # A bound on a class of high valuation excess

Pairwise sums have all their prime factors in `S`, whereas the same need not
be true of the distances. In particular the total signed remainder
`∑ p ∈ S, (vₚ(|b-c|) - vₚ(b+c)) log p` is nonpositive for `b ≠ c`.
If a class consists of high-excess neighbors at one prime, that prime has a
large *positive* remainder on every pair of its class. The diagonal errors at
the other primes must be large enough in total to compensate for it.
-/

namespace Erdos126

open scoped Classical

theorem class_cap {A S : Finset ℕ} {M : ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hM : ∀ a ∈ A, a ≤ M) (hS : ∀ p ∈ S, p.Prime)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    {a p : ℕ} (ha : a ∈ A) (hp : p ∈ S) {t : ℝ} (ht : 0 < t) :
    ((A.filter fun b => t ≤ xcess p a b).card : ℝ) ≤
      1 + (S.card : ℝ) * Real.log (2*M : ℕ) / t := by
  classical
  let B := A.filter fun b => t ≤ xcess p a b
  let H := Real.log (2*M : ℕ)
  have hH : 0 ≤ H := Real.log_natCast_nonneg _
  let R (q : ℕ) (e : ℕ × ℕ) := wval q (Nat.dist e.1 e.2) - wval q (e.1+e.2)
  let F (q : ℕ) := ∑ e ∈ B.offDiag, R q e
  have hsub : B ⊆ A := Finset.filter_subset _ _
  have neg : ∑ q ∈ S, F q ≤ 0 := by
    dsimp only [F]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro e he
    rcases Finset.mem_offDiag.mp he with ⟨hb, hc, hbc⟩
    have hdist := Nat.dist_pos_of_ne hbc
    have hdist' : Nat.dist e.1 e.2 ≤ e.1+e.2 := by unfold Nat.dist; omega
    have hsm := hsum _ (hsub hb) _ (hsub hc) hbc
    dsimp only [R]
    rw [Finset.sum_sub_distrib, sum_wval_eq S (by omega) hsm]
    exact sub_nonpos.mpr ((sum_wval_le S hdist).trans
      (Real.log_le_log (by exact_mod_cast hdist) (by exact_mod_cast hdist')))
  have rem (q : ℕ) (hq : q ∈ S) : -(B.card * H) ≤ F q := by
    simpa only [F, R, H, wval, sub_mul] using
      collision_remainder B (fun b hb => hM b (hsub hb)) (hS q hq)
  have high : (B.offDiag.card : ℝ) * t ≤ F p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    rcases Finset.mem_offDiag.mp he with ⟨hb, hc, hbc⟩
    have he1 := (Finset.mem_filter.mp hb).2
    have he2 := (Finset.mem_filter.mp hc).2
    simpa only [R, wval, sub_mul] using
      classcap_local (hpos a ha) (hpos _ (hsub hb)) (hpos _ (hsub hc)) hbc (hS p hp) ht he1 he2
  have hother : -((S.card : ℝ) * (B.card * H)) ≤ ∑ q ∈ S.erase p, F q := by
    have hcard : ((S.erase p).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
    calc
      _ ≤ -(((S.erase p).card : ℝ) * (B.card * H)) := by gcongr
      _ = ∑ _q ∈ S.erase p, -(B.card * H) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun q hq => rem q (Finset.mem_of_mem_erase hq)
  rw [← S.sum_erase_add F hp] at neg
  change (B.card : ℝ) ≤ 1 + (S.card : ℝ) * H / t
  by_cases hB : B.card = 0
  · rw [hB, Nat.cast_zero]; positivity
  have hc : (0 : ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hcount : (B.offDiag.card : ℝ) = B.card * ((B.card : ℝ)-1) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ B.card)]
    norm_num
  rw [hcount] at high
  have hle : (B.card : ℝ) * (((B.card : ℝ)-1)*t) ≤ B.card * (S.card * H) := by
    linarith only [high, hother, neg]
  have hl := le_of_mul_le_mul_left hle hc
  linarith only [(le_div_iff₀ ht).mpr hl]

end Erdos126
