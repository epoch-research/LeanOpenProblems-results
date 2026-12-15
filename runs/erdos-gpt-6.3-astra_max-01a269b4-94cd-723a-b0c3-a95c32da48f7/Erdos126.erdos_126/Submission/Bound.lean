import Submission.Counting
import Mathlib.Algebra.BigOperators.Associated

/-!
# A cubic bound in terms of the number of primes

Let `H` be the largest reduced numerator and `r` the number of primes
in the sums. A star consists of the points `x` for which a fixed prime
power dividing `num z x` is large compared to `H`. We first use the
product bound on its leaves, then cover using just two centers.
-/

open Finset

namespace Erdos126

variable {A B X : Finset ℕ} {p k H r x z : ℕ}

def sumProduct (A : Finset ℕ) := ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)

abbrev sumPrimes (A : Finset ℕ) := (sumProduct A).primeFactors

lemma sumProduct_pos (A : Finset ℕ) : 0 < sumProduct A := by
  apply prod_pos
  rintro ⟨x, y⟩ ha
  have h : x ≠ y := (mem_offDiag.mp ha).2.2
  change 0 < x+y
  omega

lemma num_prime_subset (hz : z ∈ A) (hx : x ∈ A) (hne : z ≠ x) :
    (num z x).primeFactors ⊆ sumPrimes A := by
  apply Nat.primeFactors_mono _ (sumProduct_pos A).ne'
  apply (num_dvd_sum z x).trans
  have h : (z, x) ∈ A.offDiag := mem_offDiag.mpr ⟨hz, hx, hne⟩
  exact dvd_prod_of_mem (fun ⟨a, b⟩ => a + b) h

lemma prodNum_prime_subset (hBA : B ⊆ A) :
    (prodNum B).primeFactors ⊆ sumPrimes A := by
  apply Nat.primeFactors_mono _ (sumProduct_pos A).ne'
  have h : prodNum B ∣ sumProduct B := by
    apply prod_dvd_prod_of_dvd
    rintro ⟨x, y⟩ _
    exact num_dvd_sum x y
  exact h.trans (prod_dvd_prod_of_subset _ _ _ (offDiag_mono hBA))

/-- Bound the size of a set of leaves having the same large prime power
in all the reduced sums to `z`. -/
lemma star_size (hB : ∀ x ∈ B, 0 < x) (hb : ∀ x ∈ B, ∀ y ∈ B, num x y ≤ H)
    (hH : 1 < H) (hr : 0 < r) (hc : (prodNum B).primeFactors.card ≤ r)
    (hz : 0 < z) (hp : p.Prime) (hk : 0 < k) (hlarge : H ≤ (p ^ k) ^ (r * 3))
    (hs : ∀ x ∈ B, p ^ k ∣ num z x) : B.card ≤ 3 * r ^ 2 := by
  by_cases hm : 1 < B.card
  · have hd : ∀ a ∈ B.offDiag, p ^ k ∣ den a.1 a.2 := by
      intro a ha
      obtain ⟨hx, hy, _⟩ := mem_offDiag.mp ha
      exact dvd_den_of_star hp hk hz (hB _ hx) (hB _ hy) (hs _ hx) (hs _ hy)
    have hn : p ∉ (prodNum B).primeFactors := by
      intro h
      apply hp.prime.not_dvd_finsetProd (S := B.offDiag)
        (g := fun a => num a.1 a.2) _ (Nat.dvd_of_mem_primeFactors h)
      intro a ha hpa
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa (Nat.dvd_of_pow_dvd hk (hd _ ha))
        (coprime_num_den (hB _ (mem_offDiag.mp ha).1) _)
    have hpow : p ^ (k * B.offDiag.card) ∣ prodDen B := by
      rw [pow_mul, ← prod_const]
      exact prod_dvd_prod_of_dvd _ _ hd
    have h₀ : 0 < H := by omega
    have hi : (p ^ k) ^ B.offDiag.card < (p ^ k) ^ (B.card * (3 * r ^ 2)) := by
      calc
        _ = p ^ (k * B.offDiag.card) := (pow_mul _ _ _).symm
        _ < (H ^ B.card) ^ (prodNum B).primeFactors.card :=
          product_bound hB hm h₀ hb hp hn hpow
        _ ≤ (H ^ B.card) ^ r := Nat.pow_le_pow_right (Nat.pow_pos h₀) hc
        _ ≤ (((p ^ k) ^ (r * 3)) ^ B.card) ^ r := by
          exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hlarge _) _
        _ = (p ^ k) ^ (B.card * (3 * r ^ 2)) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
    rw [Nat.pow_lt_pow_iff_right (Nat.one_lt_pow hk.ne' hp.one_lt), offDiag_card,
      ← Nat.mul_sub_one] at hi
    have := Nat.lt_of_mul_lt_mul_left hi
    omega
  · have : 0 < 3 * r ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
    omega

/-- Leaves for the center `z` and prime `p`. -/
def leaves (X : Finset ℕ) (H r z p : ℕ) : Finset ℕ :=
  X.filter fun x => H ≤ (p ^ (num z x).factorization p) ^ (r * 3)

lemma card_leaves (hXA : X ⊆ A) (hX : ∀ x ∈ X, 0 < x) (hH : 1 < H)
    (hb : ∀ x ∈ X, ∀ y ∈ X, num x y ≤ H) (hz : 0 < z) (hp : p ∈ sumPrimes A) :
    (leaves X H (sumPrimes A).card z p).card ≤ 3 * (sumPrimes A).card ^ 2 := by
  let r := (sumPrimes A).card
  let B := leaves X H r z p
  have hBX : B ⊆ X := filter_subset _ _
  rcases B.eq_empty_or_nonempty with he | hne
  · exact (card_eq_zero.mpr he).le.trans (Nat.zero_le _)
  obtain ⟨y, hy, hmin⟩ := exists_min_image B (fun x => (num z x).factorization p) hne
  let k := (num z y).factorization p
  have hlarge : H ≤ (p ^ k) ^ (r * 3) := (mem_filter.mp hy).2
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, one_pow] at hlarge
    omega
  have hp' := Nat.prime_of_mem_primeFactors hp
  apply star_size (B := B) (fun x hx => hX x (hBX hx))
    (fun x hx y hy => hb x (hBX hx) y (hBX hy)) hH (card_pos.mpr ⟨p, hp⟩)
    (card_le_card (prodNum_prime_subset (hBX.trans hXA))) hz hp' hk hlarge
  intro x hx
  exact (hp'.pow_dvd_iff_le_factorization (num_pos hz x).ne').mpr (hmin x hx)

private lemma exists_large_power {n : ℕ} (hn : 1 < n) :
    ∃ p ∈ n.primeFactors, n ≤ (p ^ n.factorization p) ^ n.primeFactors.card := by
  have ht : n.primeFactors.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, Nat.primeFactors_eq_empty]
    omega
  obtain ⟨p, hp, hmax⟩ := exists_max_image n.primeFactors (fun q => q ^ n.factorization q) ht
  refine ⟨p, hp, ?_⟩
  calc
    n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ ≤ ∏ _ ∈ n.primeFactors, p ^ n.factorization p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) hmax
    _ = _ := prod_const _

lemma mem_leaves_union (hXA : X ⊆ A) (hH : 1 < H) (hz : z ∈ X) (hz₀ : 0 < z)
    (hx : x ∈ X) (hlarge : H ≤ num z x ^ 3) :
    x ∈ (sumPrimes A).biUnion (leaves X H (sumPrimes A).card z) := by
  have hn : 1 < num z x := (Nat.one_lt_pow_iff (by decide : 3 ≠ 0)).mp (hH.trans_le hlarge)
  have hne : z ≠ x := by
    rintro rfl
    exact hn.ne' (num_self hz₀)
  have ht := num_prime_subset (hXA hz) (hXA hx) hne
  obtain ⟨p, hp, hpow⟩ := exists_large_power hn
  refine mem_biUnion.mpr ⟨p, ht hp, mem_filter.mpr ⟨hx, hlarge.trans ?_⟩⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact hpow.trans (Nat.pow_le_pow_right (Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)
    (card_le_card ht))

/-- Use the endpoints `u,v` of a largest reduced numerator as centers.
The triangle estimate puts each `x` in one of `2 * r` sets of leaves. -/
lemma positive_card_bound (hXA : X ⊆ A) (hX : ∀ x ∈ X, 0 < x) (hm : 1 < X.card) :
    X.card ≤ 6 * (sumPrimes A).card ^ 3 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hm
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := exists_max_image (X ×ˢ X) (fun a => num a.1 a.2)
    ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
  have hu : u ∈ X := (mem_product.mp huv).1
  have hv : v ∈ X := (mem_product.mp huv).2
  let H := num u v
  have hb : ∀ a ∈ X, ∀ b ∈ X, num a b ≤ H :=
    fun a ha b hb => hmax (a, b) (mem_product.mpr ⟨ha, hb⟩)
  have hH : 1 < H := (one_lt_num (hX _ hx) (hX _ hy) hxy).trans_le (hb x hx y hy)
  have hne : u ≠ v := by
    rintro rfl
    exact hH.ne' (num_self (hX _ hu))
  let S := sumPrimes A
  let r := S.card
  let cover := fun z => S.biUnion (leaves X H r z)
  have hcover : X ⊆ cover u ∪ cover v := by
    intro a ha
    apply mem_union.mpr
    exact (num_le_cube_or (hX _ hu) (hX _ hv) (hX _ ha) hne).imp
      (mem_leaves_union hXA hH hu (hX _ hu) ha) (mem_leaves_union hXA hH hv (hX _ hv) ha)
  have hc : ∀ z ∈ X, (cover z).card ≤ r * (3 * r ^ 2) := by
    intro z hz
    apply card_biUnion_le.trans
    exact sum_le_card_nsmul S _ _ fun _ hp => card_leaves hXA hX hH hb (hX _ hz) hp
  calc
    X.card ≤ (cover u ∪ cover v).card := card_le_card hcover
    _ ≤ (cover u).card + (cover v).card := card_union_le _ _
    _ ≤ r * (3 * r ^ 2) + r * (3 * r ^ 2) := Nat.add_le_add (hc u hu) (hc v hv)
    _ = 6 * r ^ 3 := by ring

/-- A bound for arbitrary sets, allowing zero and sets of size at most two. -/
theorem card_le_cubic (A : Finset ℕ) : A.card ≤ 2 + 6 * (sumPrimes A).card ^ 3 := by
  have he : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h : 0 ∈ A
    · exact (card_erase_add_one h).ge
    rw [erase_eq_of_notMem h]
    omega
  by_cases hm : 1 < (A.erase 0).card
  · have hpos : ∀ x ∈ A.erase 0, 0 < x := fun _ hx => Nat.pos_of_ne_zero (mem_erase.mp hx).1
    have := positive_card_bound (erase_subset 0 A) hpos hm
    omega
  · omega

end Erdos126
