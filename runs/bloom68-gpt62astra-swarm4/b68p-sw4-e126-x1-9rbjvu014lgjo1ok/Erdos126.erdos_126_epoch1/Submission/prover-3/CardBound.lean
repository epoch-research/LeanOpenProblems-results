import Submission.Cluster
import Submission.RowNeg
import Submission.Row126
import Submission.Triangle126
import Submission.Spread

/-!
# A polynomial bound for smooth restricted sumsets

The signed congruence kernels at primes in `S` have a sum with nonpositive
entries off the diagonal: the prime powers in `a+b` account for its entire
logarithm. Their negative parts control the rational height of `a/b`, so
kernel positivity bounds the squared heights in each row. Primitivity
supplies a pair far enough apart for the triangle inequality to convert
two of those row bounds into a bound for the number of vertices.
-/

namespace E126
open Finset

private lemma partial_factor_logs (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [Erdos126Aux.log_eq_factorization_sum (S := S ∪ n.primeFactors) hn Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

private lemma total_offdiag (S : Finset ℕ) {M a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b)
    (hprime : ∀ p ∈ S, p.Prime) (hs : (a+b).primeFactors ⊆ S) :
    (∑ p ∈ S, Kernel M p a b) ≤ 0 := by
  have hd := (Nat.dist_pos_of_ne hab).ne'
  have hsum : a+b ≠ 0 := by omega
  have hle : Nat.dist a b ≤ a+b := by simp [Nat.dist]; omega
  have he : ∀ p ∈ S, Kernel M p a b =
      ((Nat.dist a b).factorization p : ℝ)*Real.log p - ((a+b).factorization p : ℝ)*Real.log p := by
    intro p hp; rw [kernel_offdiag (hprime p hp) ha hb hab, sub_mul]
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib,
    ← Erdos126Aux.log_eq_factorization_sum hsum hs, sub_nonpos]
  exact (partial_factor_logs S hd).trans <|
    Real.log_le_log (Nat.cast_pos.mpr (Nat.dist_pos_of_ne hab)) (by exact_mod_cast hle)

lemma height_row_of_smooth {A S : Finset ℕ} {M b : ℕ}
    (hM : 0 < M) (hB : ∀ a ∈ A, a ≤ M) (hb : b ∈ A) (hA : ∀ a ∈ A, 0 < a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    (∑ a ∈ A, (ratioHeight a b)^2) ≤ 4 * (S.card : ℝ)^3 * (Real.log (2*M : ℕ))^2 := by
  have hH := Real.log_pos (show (1:ℝ) < ((2*M : ℕ) : ℝ) by exact_mod_cast (show 1 < 2*M by omega))
  apply signed_height_row_bound A S (Kernel M) hH
    (fun p hp w => kernel_positive A M (hprime p hp) w)
    (fun p _ a _ b _ => kernel_symm M p a b)
    (fun p hp a _ => kernel_diag M p a (hprime p hp) hM)
    (fun a ha b hb hab => total_offdiag S (hB a ha) (hB b hb) hab hprime (hs a ha b hb hab)) hb
  · intro a _; exact Real.log_natCast_nonneg _
  · intro a ha
    by_cases hab : a=b
    · subst a
      simp only [ratioHeight, ratioSize, max_self, Nat.gcd_self, Nat.div_self (hA b hb),
        Nat.cast_one, Real.log_one, zero_div]
      exact Finset.sum_nonneg fun p _ => le_max_left ..
    · refine (Erdos126Aux.far_has_positive_place_sum (hA a ha) (hA b hb) hab
        (hs a ha b hb hab)).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro p hp
      rw [kernel_offdiag (hprime p hp) (hB a ha) (hB b hb) hab, ← neg_mul, neg_sub]

private lemma primitive_card_bound {A S : Finset ℕ} (hc : 2 ≤ A.card)
    (hA : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1) (hprime : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 64 * (S.card+1)^5 := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let M := A.max' hne
  have hM : M ∈ A := A.max'_mem hne
  let H := Real.log (2*M : ℕ)
  have hpM := hA M hM
  have hpH : 0 < H := Real.log_pos (by exact_mod_cast (show 1 < 2*M by omega))
  let s : ℝ := S.card
  obtain ⟨t, ht, hspread⟩ := primitive_max'_height_spread hc hA hg hs
  let D := ratioHeight t M
  change H ≤ D * (s+2) at hspread
  have hD : 0 < D := pos_of_mul_pos_left (hpH.trans_le hspread) (by dsimp [s]; positivity)
  have hrow (b) (hb : b ∈ A) : (∑ a ∈ A, (ratioHeight a b)^2) ≤ 4*s^3*H^2 :=
    height_row_of_smooth hpM (fun a ha => A.le_max' a ha) hb hA hprime hs
  have hpair (a) (ha : a ∈ A) : D^2 ≤ 2 * (ratioHeight a t)^2 + 2 * (ratioHeight a M)^2 := by
    have htriangle := ratioHeight_triangle (a:=t) (b:=a) (c:=M) (hA t ht) (hA a ha) hpM
    rw [ratioHeight_comm t a] at htriangle
    have hsq := pow_le_pow_left₀ hD.le htriangle 2
    nlinarith [sq_nonneg (ratioHeight a t - ratioHeight a M)]
  have hcs := Finset.sum_le_sum hpair
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hcs
  have hbound : A.card * D^2 ≤ 16*s^3*H^2 := by linarith [hrow t ht, hrow M hM]
  have hsub : H^2 ≤ D^2 * (s+2)^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hpH.le hspread 2
  have hcoeff : 0 ≤ 16*s^3 := by dsimp [s]; positivity
  have hnat : (A.card:ℝ) ≤ 16*s^3*(s+2)^2 := by
    apply le_of_mul_le_mul_right (a:=D^2) _ (sq_pos_of_pos hD)
    nlinarith [hbound.trans (mul_le_mul_of_nonneg_left hsub hcoeff)]
  dsimp [s] at hnat
  have hcast : A.card ≤ 16*S.card^3*(S.card+2)^2 := by exact_mod_cast hnat
  refine hcast.trans ?_
  nlinarith [Nat.zero_le S.card, Nat.zero_le (S.card^2), Nat.zero_le (S.card^3),
    Nat.zero_le (S.card^4), Nat.zero_le (S.card^5)]

/-- A positive set with `s` primes supporting all its off-diagonal sums has size
at most `64(s+1)^5`. The common gcd of the set need not be one. -/
theorem smooth_sum_card_bound (A S : Finset ℕ) (hc : 2 ≤ A.card) (hA : ∀ a ∈ A, 0 < a)
    (hprime : ∀ p ∈ S, p.Prime)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 64 * (S.card+1)^5 := by
  obtain ⟨B, hcard, hB, hg, hsB⟩ := exists_primitive_clique
    (Finset.card_pos.mp (show 0 < A.card by omega)) hA hs
  rw [← hcard] at hc ⊢
  exact primitive_card_bound hc hB hg hprime hsB

end E126
