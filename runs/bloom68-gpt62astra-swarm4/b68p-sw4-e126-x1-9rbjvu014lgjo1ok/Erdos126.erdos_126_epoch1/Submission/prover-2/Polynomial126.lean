import Submission.Cluster
import Submission.Row126
import Submission.RowNeg
import Submission.Spread
import Submission.Triangle126

/-!
# Polynomial upper bound on the size of a smooth restricted-sum clique

After dividing the elements of the clique by their common gcd, a height spread
estimate gives two vertices far apart relative to the logarithmic size of the
largest vertex. The column estimate for the signed congruence kernels bounds the
sum of squared distances from each of these two vertices. The triangle inequality
then gives a bound for the number of vertices depending only polynomially on
the number of allowed primes.
-/
namespace E126

private theorem partial_log_le (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun p _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    _ = _ := (Erdos126Aux.log_eq_factorization_sum hn Finset.subset_union_right).symm

private theorem kernel_total_nonpos {M a b : ℕ} (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (ha : a ≤ M) (hb : b ≤ M) (hne : a ≠ b) (hS : (a+b).primeFactors ⊆ S) :
    ∑ p ∈ S, Kernel M p a b ≤ 0 := by
  have hd := Nat.dist_pos_of_ne hne
  have hs : a+b ≠ 0 := by omega
  have hd' : Nat.dist a b ≤ a+b := by simp [Nat.dist]; omega
  have hlogs := Real.log_le_log (Nat.cast_pos.mpr hd) (show ((Nat.dist a b : ℕ) : ℝ) ≤ a+b by exact_mod_cast hd')
  have hlin : ∑ p ∈ S, Kernel M p a b =
      (∑ p ∈ S, ((Nat.dist a b).factorization p : ℝ) * Real.log p) - Real.log (a+b : ℕ) := by
    rw [Erdos126Aux.log_eq_factorization_sum hs hS, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ (kernel_offdiag (hprime p hp) ha hb hne).trans (sub_mul ..)
  rw [hlin]
  simpa only [Nat.cast_add] using sub_nonpos.mpr ((partial_log_le S hd.ne').trans (by simpa using hlogs))

private theorem h_nonneg {a b : ℕ} (ha : 0 < a) : 0 ≤ ratioHeight a b :=
  Real.log_nonneg (Nat.one_le_cast.mpr (ratioSize_pos ha))

private theorem mass_le_neg (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) {M a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M)
    (hS : a ≠ b → (a+b).primeFactors ⊆ S) :
    ratioHeight a b / 2 ≤ ∑ p ∈ S, max 0 (-Kernel M p a b) := by
  by_cases he : a=b
  · subst b
    simp only [ratioHeight,ratioSize,max_self,Nat.gcd_self,Nat.div_self ha,Nat.cast_one,Real.log_one,zero_div]
    exact Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  · calc
      _ ≤ ∑ p ∈ S, max 0 ((((a+b).factorization p : ℝ) - ((Nat.dist a b).factorization p : ℝ)) * Real.log p) :=
        Erdos126Aux.far_has_positive_place_sum ha hb he (hS he)
      _ = _ := Finset.sum_congr rfl fun p hp ↦ by
        rw [kernel_offdiag (hprime p hp) haM hbM he, ← neg_mul, neg_sub]

/-- For primitive positive inputs, the cardinality is polynomially bounded by support size. -/
theorem card_le_poly_primitive {A S : Finset ℕ} (hcard : 2 ≤ A.card)
    (hA : ∀ a ∈ A, 0<a) (hprim : A.gcd id = 1) (hprime : ∀ p ∈ S, p.Prime)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 64*(S.card+1)^5 := by
  classical
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let M := A.max' hne
  have hM : M ∈ A := Finset.max'_mem A hne
  have hposM : 0 < M := hA M hM
  have haM (a : ℕ) (ha : a ∈ A) : a ≤ M := A.le_max' a ha
  let H := Real.log (2*M : ℕ)
  let s : ℝ := S.card
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hH : 0 < H := Real.log_pos (by exact_mod_cast (show 1 < 2*M by omega))
  obtain ⟨t, ht, hspread⟩ := primitive_max'_height_spread hcard hA hprim hS
  change H ≤ ratioHeight t M * (s+2) at hspread
  have row (b : ℕ) (hb : b ∈ A) : (∑ a ∈ A, (ratioHeight a b)^2) ≤ 4*s^3*H^2 := by
    apply signed_height_row_bound A S (Kernel M) hH
        (fun p hp ↦ kernel_positive A M (hprime p hp))
        (fun p _ i _ j _ ↦ kernel_symm M p i j)
        (fun p hp i _ ↦ kernel_diag M p i (hprime p hp) hposM)
        (fun i hi j hj hij ↦ kernel_total_nonpos S hprime (haM i hi) (haM j hj) hij (hS i hi j hj hij))
        hb (fun a ↦ ratioHeight a b)
    · intro a ha; exact h_nonneg (hA a ha)
    · intro a ha; exact mass_le_neg S hprime (hA a ha) (hA b hb) (haM a ha) (haM b hb) (hS a ha b hb)
  let D := ratioHeight t M
  have hDpos : 0 < D := pos_of_mul_pos_left (hH.trans_le hspread) (by linarith : 0 ≤ s+2)
  have hsm : (A.card : ℝ) * D^2 ≤ 16*s^3*H^2 := by
    calc
      _ = ∑ a ∈ A, D^2 := by simp
      _ ≤ ∑ a ∈ A, (2*(ratioHeight a M)^2 + 2*(ratioHeight a t)^2) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have htri : D ≤ ratioHeight a t + ratioHeight a M := by
          rw [ratioHeight_comm a t]; exact ratioHeight_triangle (hA t ht) (hA a ha) hposM
        nlinarith [pow_le_pow_left₀ hDpos.le htri 2, sq_nonneg (ratioHeight a t-ratioHeight a M)]
      _ = 2*(∑ a ∈ A, (ratioHeight a M)^2)+2*(∑ a ∈ A, (ratioHeight a t)^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by linarith [row M hM,row t ht]
  have hpow : H^2 ≤ D^2 * (s+2)^2 := by simpa only [mul_pow] using pow_le_pow_left₀ hH.le hspread 2
  have hcancel : (A.card : ℝ) ≤ 16*s^3*(s+2)^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hDpos)).mp
    calc
      _ ≤ _ := hsm
      _ ≤ 16*s^3*(D^2*(s+2)^2) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hgr : 0 ≤ 64*(s+1)^5 - 16*s^3*(s+2)^2 := by ring_nf; positivity
  have hn : (A.card : ℝ) ≤ 64*(s+1)^5 := by linarith
  dsimp [s] at hn
  exact_mod_cast hn

/-- The same bound holds before dividing the set by its gcd. -/
theorem card_le_poly (A S : Finset ℕ) (hcard : 2 ≤ A.card) (hA : ∀ a ∈ A, 0<a)
    (hprime : ∀ p ∈ S, p.Prime) (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 64*(S.card+1)^5 := by
  obtain ⟨B, heq, hB, hprim, hsmooth⟩ := exists_primitive_clique (Finset.card_pos.mp (by omega : 0 < A.card)) hA hS
  rw [← heq] at hcard ⊢
  exact card_le_poly_primitive hcard hB hprim hprime hsmooth

end E126
