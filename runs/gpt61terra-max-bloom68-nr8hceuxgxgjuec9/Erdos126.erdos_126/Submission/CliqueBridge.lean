import Submission.Basic
import Submission.Asymptotic

/-!
# Finite bridge from positive smooth cliques to the exact score

The product here is the ordered `offDiag` product used by the asymptotic
specification.  The only conditional input in the main theorem is the
uniform polynomial bound for positive cliques supported on at least two
primes.  Prime supports of size zero or one are handled separately.
-/

namespace Erdos126Support.CliqueBridge

open Finset

/-- Every factor of the off-diagonal product is positive, even when `0 ∈ A`. -/
theorem pairProduct_pos (A : Finset ℕ) : 0 < Asymptotic.pairProduct A := by
  unfold Asymptotic.pairProduct
  apply Finset.prod_pos
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

/-- Every distinct pair sum divides the exact ordered off-diagonal product. -/
theorem pair_sum_dvd_pairProduct {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    a + b ∣ Asymptotic.pairProduct A := by
  unfold Asymptotic.pairProduct
  exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (a := (a, b)) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- Pair sums are supported on the prime factors of the exact ordered product. -/
theorem smoothSums_pairProduct_primeFactors (A : Finset ℕ) :
    SmoothSums (Asymptotic.pairProduct A).primeFactors A := by
  have hprod : Asymptotic.pairProduct A ∈
      Nat.factoredNumbers (Asymptotic.pairProduct A).primeFactors :=
    Nat.mem_factoredNumbers_of_primeFactors_subset (ne_of_gt (pairProduct_pos A))
      (Finset.Subset.rfl)
  intro a ha b hb hab
  exact Nat.mem_factoredNumbers_of_dvd hprod (pair_sum_dvd_pairProduct ha hb hab)

/-- Smoothness is preserved when vertices are discarded. -/
theorem smoothSums_subset {S A B : Finset ℕ} (h : SmoothSums S A) (hBA : B ⊆ A) :
    SmoothSums S B := by
  intro a ha b hb hab
  exact h a (hBA ha) b (hBA hb) hab

/-- Erasing zero produces a positive finite set. -/
theorem positive_erase_zero (A : Finset ℕ) : Positive (A.erase 0) := by
  intro x hx
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
  omega

/-- Erasing zero loses at most one vertex. -/
theorem card_le_card_erase_zero_add_one (A : Finset ℕ) :
    A.card ≤ (A.erase 0).card + 1 := by
  have h : A.card - 1 ≤ (A.erase 0).card := Finset.pred_card_le_card_erase
  omega

/-- A positive integer supported on a singleton is a power of that element,
including the zeroth power `1`.  This follows from its prime factorization. -/
theorem eq_pow_of_mem_factoredNumbers_singleton {p n : ℕ}
    (hn : n ∈ Nat.factoredNumbers {p}) : n = p ^ n.factorization p := by
  have hsub : n.primeFactors ⊆ {p} := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization (Nat.ne_zero_of_mem_factoredNumbers hn)
    _ = ∏ q ∈ ({p} : Finset ℕ), q ^ n.factorization q := by
      apply Finset.prod_subset hsub
      intro q hq hnq
      have hzero : n.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hnq
      simp [hzero]
    _ = p ^ n.factorization p := by simp

/-- Distinct powers of a natural number at least two differ by a factor of at least two. -/
theorem two_mul_pow_le_of_pow_lt {p i j : ℕ} (hp : 2 ≤ p) (hij : p ^ i < p ^ j) :
    2 * p ^ i ≤ p ^ j := by
  have hp1 : 1 < p := by omega
  have hindex : i + 1 ≤ j := by
    have h := (Nat.pow_lt_pow_iff_right hp1).mp hij
    omega
  have hnext : p ^ (i + 1) ≤ p ^ j :=
    (Nat.pow_le_pow_iff_right hp1).mpr hindex
  calc
    2 * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right (p ^ i) hp
    _ = p ^ (i + 1) := by simp [pow_succ, Nat.mul_comm]
    _ ≤ p ^ j := hnext

/-- An empty prime support allows at most one positive vertex. -/
theorem card_le_one_of_positive_empty_smooth {X : Finset ℕ}
    (hpos : Positive X) (hsmooth : SmoothSums ∅ X) : X.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hsum := hsmooth x hx y hy hxy
  rw [Nat.factoredNumbers_empty] at hsum
  have hsum' : x + y = 1 := by simpa using hsum
  have hxpos := hpos x hx
  have hypos := hpos y hy
  omega

/-- A positive clique supported on one prime has at most two vertices.
The first three order statistics give two sums with the larger strictly less
than twice the smaller, whereas distinct powers of a prime cannot be so close. -/
theorem card_le_two_of_positive_singleton_smooth {p : ℕ} {X : Finset ℕ}
    (hp : p.Prime) (hpos : Positive X) (hsmooth : SmoothSums {p} X) : X.card ≤ 2 := by
  by_contra hcard
  have hthree : 2 < X.card := by omega
  let f : Fin X.card ↪o ℕ := X.orderEmbOfFin rfl
  let i : Fin X.card := ⟨0, by omega⟩
  let j : Fin X.card := ⟨1, by omega⟩
  let k : Fin X.card := ⟨2, by omega⟩
  let x := f i
  let y := f j
  let z := f k
  have hx : x ∈ X := X.orderEmbOfFin_mem rfl i
  have hy : y ∈ X := X.orderEmbOfFin_mem rfl j
  have hz : z ∈ X := X.orderEmbOfFin_mem rfl k
  have hxy : x < y := f.strictMono (by simp [i, j])
  have hyz : y < z := f.strictMono (by simp [j, k])
  have hxpos : 0 < x := hpos x hx
  have hlt : x + z < y + z := Nat.add_lt_add_right hxy z
  have hlt_two : y + z < 2 * (x + z) := by omega
  have hsx : x + z ∈ Nat.factoredNumbers {p} :=
    hsmooth x hx z hz (ne_of_lt (lt_trans hxy hyz))
  have hsy : y + z ∈ Nat.factoredNumbers {p} :=
    hsmooth y hy z hz (ne_of_lt hyz)
  have hxpow := eq_pow_of_mem_factoredNumbers_singleton hsx
  have hypow := eq_pow_of_mem_factoredNumbers_singleton hsy
  have hpows : p ^ (x + z).factorization p < p ^ (y + z).factorization p := by
    rw [← hxpow, ← hypow]
    exact hlt
  have hgap := two_mul_pow_le_of_pow_lt hp.two_le hpows
  rw [← hxpow, ← hypow] at hgap
  exact (not_le_of_gt hlt_two) hgap

/-- Prime support of cardinality at most one forces a positive smooth clique
to have at most two vertices. -/
theorem card_le_two_of_positive_smooth_small_support {S X : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hS : S.card ≤ 1)
    (hpos : Positive X) (hsmooth : SmoothSums S X) : X.card ≤ 2 := by
  by_cases hzero : S.card = 0
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp hzero
    subst S
    have hsmall := card_le_one_of_positive_empty_smooth hpos hsmooth
    omega
  · have hone : S.card = 1 := by omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hone
    have hp : p.Prime := hprime p (by simp)
    exact card_le_two_of_positive_singleton_smooth hp hpos hsmooth

/-- The exact finite bridge.  The displayed hypothesis is the sole conditional
input: a uniform bound for positive smooth cliques supported on at least two
primes.  The score is the prime-factor count of the original ordered `offDiag`
product, with no enlargement or shift of the support. -/
theorem finite_bridge
    (hclique : ∀ S X : Finset ℕ,
      (∀ p ∈ S, p.Prime) → 2 ≤ S.card → Positive X → SmoothSums S X →
        X.card ≤ 34 * S.card ^ 6) :
    ∀ A : Finset ℕ, A.card ≤ 34 * (Asymptotic.score A) ^ 6 + 1 ∨ A.card ≤ 3 := by
  intro A
  let S := (Asymptotic.pairProduct A).primeFactors
  let X := A.erase 0
  have hprime : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hpos : Positive X := positive_erase_zero A
  have hsmooth : SmoothSums S X :=
    smoothSums_subset (smoothSums_pairProduct_primeFactors A) (Finset.erase_subset 0 A)
  have hcard : A.card ≤ X.card + 1 := card_le_card_erase_zero_add_one A
  by_cases hS : 2 ≤ S.card
  · left
    have h := hclique S X hprime hS hpos hsmooth
    change A.card ≤ 34 * S.card ^ 6 + 1
    omega
  · right
    have hsmall : S.card ≤ 1 := by omega
    have h := card_le_two_of_positive_smooth_small_support hprime hsmall hpos hsmooth
    omega

/-- The positive smooth-clique bound therefore supplies the hypothesis of the
exact asymptotic transfer from `Submission.Asymptotic`. -/
theorem erdos_126_of_positive_smooth_clique_bound
    (hclique : ∀ S X : Finset ℕ,
      (∀ p ∈ S, p.Prime) → 2 ≤ S.card → Positive X → SmoothSums S X →
        X.card ≤ 34 * S.card ^ 6) :
    ∀ (f : ℕ → ℕ), Asymptotic.IsMaximalAddFactorsCard f →
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) Filter.atTop Filter.atTop :=
  Asymptotic.erdos_126_of_polynomial_clique_bound (finite_bridge hclique)

end Erdos126Support.CliqueBridge
