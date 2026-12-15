import Submission.Reduced
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting prime powers in the reduced products

At each prime-power level compare pairs with opposite residues to pairs
with equal residues. This costs at most the diagonal, once per level.
-/

open Finset

namespace Erdos126

section Pairs

variable {α β : Type*} [DecidableEq β]

private lemma count_matches (B : Finset α) (f g : α → β) (T : Finset β)
    (hf : ∀ x ∈ B, f x ∈ T) :
    #{a ∈ B ×ˢ B | f a.1 = g a.2} =
      ∑ t ∈ T, #{x ∈ B | f x = t} * #{y ∈ B | g y = t} := by
  have hm : Set.MapsTo (fun a : α × α => f a.1)
      ↑{a ∈ B ×ˢ B | f a.1 = g a.2} ↑T := by
    intro a ha
    exact hf a.1 (mem_product.mp (mem_filter.mp ha).1).1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro t _
  rw [← card_product]
  congr 1
  ext a
  simp only [mem_filter, mem_product]
  grind

/-- Cross matches are bounded by the average of the two self-match counts. -/
private lemma twice_count_matches_le (B : Finset α) (f g : α → β) :
    2 * #{a ∈ B ×ˢ B | f a.1 = g a.2} ≤
      #{a ∈ B ×ˢ B | f a.1 = f a.2} + #{a ∈ B ×ˢ B | g a.1 = g a.2} := by
  let T := B.image f ∪ B.image g
  have hf : ∀ x ∈ B, f x ∈ T := fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hg : ∀ x ∈ B, g x ∈ T := fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  rw [count_matches B f g T hf, count_matches B f f T hf, count_matches B g g T hg,
    mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  rw [← mul_assoc, ← sq, ← sq]
  exact two_mul_le_add_sq _ _

end Pairs

variable {B : Finset ℕ} {q k H : ℕ}

lemma level_count (hB : ∀ x ∈ B, 0 < x) (hq : q.Prime) (hk : 0 < k) :
    #{a ∈ B.offDiag | q ^ k ∣ num a.1 a.2} ≤
      B.card + #{a ∈ B.offDiag | q ^ k ∣ den a.1 a.2} := by
  let f := fun x : ℕ => key q k x (-x)
  let g := fun x : ℕ => key q k x x
  let D := fun a : ℕ × ℕ => q ^ k ∣ den a.1 a.2
  have hn : #{a ∈ B.offDiag | q ^ k ∣ num a.1 a.2} ≤
      #{a ∈ B ×ˢ B | f a.1 = g a.2} := by
    apply card_le_card
    intro a ha
    obtain ⟨hab, hd⟩ := mem_filter.mp ha
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hab
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩,
      key_neg_eq_of_num hq hk (hB _ hx) (hB _ hy) hd⟩
  have hf : #{a ∈ B ×ˢ B | f a.1 = f a.2} ≤ #{a ∈ B ×ˢ B | D a} := by
    apply card_le_card
    intro a ha
    obtain ⟨hab, he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hab,
      dvd_den_of_neg_key_eq hq (hB _ (mem_product.mp hab).1) he⟩
  have hg : #{a ∈ B ×ˢ B | g a.1 = g a.2} ≤ #{a ∈ B ×ˢ B | D a} := by
    apply card_le_card
    intro a ha
    obtain ⟨hab, he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hab, dvd_den_of_key_eq hq (hB _ (mem_product.mp hab).1) he⟩
  have hc : #{a ∈ B ×ˢ B | D a} ≤ B.card + #{a ∈ B.offDiag | D a} := by
    rw [← diag_union_offDiag, filter_union]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_right ((card_filter_le _ _).trans (diag_card _).le) _
  apply hn.trans
  apply le_trans _ hc
  have := twice_count_matches_le B f g
  omega

/-- Count all levels up to a cutoff, instead of summing truncated valuations. -/
private lemma sum_counts {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) (hq : q.Prime) (K : ℕ) :
    ∑ k ∈ Icc 1 K, #{i ∈ s | q ^ k ∣ f i} =
      ∑ i ∈ s, min K ((f i).factorization q) := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : {k ∈ Icc 1 K | q ^ k ∣ f i} = Icc 1 (min K ((f i).factorization q)) := by
    ext k
    simp only [mem_filter, mem_Icc, hq.pow_dvd_iff_le_factorization (h i hi), le_min_iff,
      and_assoc]
  rw [← card_filter, he, Nat.card_Icc]
  omega

def prodNum (B : Finset ℕ) := ∏ a ∈ B.offDiag, num a.1 a.2

def prodDen (B : Finset ℕ) := ∏ a ∈ B.offDiag, den a.1 a.2

lemma num_ne_zero (hB : ∀ x ∈ B, 0 < x) (a : ℕ × ℕ) (ha : a ∈ B.offDiag) :
    num a.1 a.2 ≠ 0 :=
  (num_pos (hB _ (mem_offDiag.mp ha).1) _).ne'

lemma den_ne_zero (a : ℕ × ℕ) (ha : a ∈ B.offDiag) : den a.1 a.2 ≠ 0 :=
  (den_pos (mem_offDiag.mp ha).2.2).ne'

lemma prodDen_pos (B : Finset ℕ) : 0 < prodDen B :=
  prod_pos fun _ ha => den_pos (mem_offDiag.mp ha).2.2

lemma prodDen_lt_prodNum (hB : ∀ x ∈ B, 0 < x) (hm : 1 < B.card) :
    prodDen B < prodNum B := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hm
  apply prod_lt_prod_of_nonempty (fun _ ha => den_pos (mem_offDiag.mp ha).2.2) _
    ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  intro a ha
  obtain ⟨hu, hv, _⟩ := mem_offDiag.mp ha
  exact den_lt_num (hB _ hu) (hB _ hv)

/-- For a fixed prime `q` the total cost of discarding the diagonal is at most
`H ^ B.card`: no level above `log_q H` can occur in a reduced numerator. -/
lemma prime_power_bound (hB : ∀ x ∈ B, 0 < x) (hH : 0 < H)
    (hb : ∀ x ∈ B, ∀ y ∈ B, num x y ≤ H) (hq : q.Prime) :
    q ^ (prodNum B).factorization q ≤ H ^ B.card * q ^ (prodDen B).factorization q := by
  let K := Nat.log q H
  have hn : (prodNum B).factorization q =
      ∑ k ∈ Icc 1 K, #{a ∈ B.offDiag | q ^ k ∣ num a.1 a.2} := by
    rw [prodNum, Nat.factorization_prod_apply (num_ne_zero hB),
      sum_counts _ _ (num_ne_zero hB) hq]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp ha
    exact (min_eq_right (Nat.le_log_of_pow_le hq.one_lt
      ((Nat.ordProj_le q (num_ne_zero hB a ha)).trans (hb _ hx _ hy)))).symm
  have hd : (∑ k ∈ Icc 1 K, #{a ∈ B.offDiag | q ^ k ∣ den a.1 a.2}) ≤
      (prodDen B).factorization q := by
    rw [sum_counts _ _ den_ne_zero hq, prodDen, Nat.factorization_prod_apply den_ne_zero]
    exact sum_le_sum fun _ _ => min_le_right _ _
  have hv : (prodNum B).factorization q ≤ K * B.card + (prodDen B).factorization q := by
    rw [hn]
    apply (sum_le_sum (s := Icc 1 K) (fun k hk => level_count hB hq (mem_Icc.mp hk).1)).trans
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.add_le_add_left hd _
  apply (Nat.pow_le_pow_right hq.pos hv).trans
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_log_le_self q hH.ne') _)

private lemma prod_prime_parts_le {n : ℕ} (hn : 0 < n) (T : Finset ℕ) :
    (∏ q ∈ T, q ^ n.factorization q) ≤ n := by
  have he : n = ∏ q ∈ T ∪ n.primeFactors, q ^ n.factorization q :=
    (Nat.prod_factorization_pow_eq_self hn.ne').symm.trans
      (Finsupp.prod_of_support_subset _ subset_union_right _ (fun _ _ => pow_zero _))
  apply Nat.le_of_dvd hn
  exact (prod_dvd_prod_of_subset _ _ _ subset_union_left).trans (dvd_of_eq he.symm)

/-- If a prime `p` is absent from the reduced numerator product, its entire
contribution to the denominator product must be paid for by the diagonal
errors at the other primes. -/
lemma product_bound {p w : ℕ} (hB : ∀ x ∈ B, 0 < x) (hm : 1 < B.card)
    (hH : 0 < H) (hb : ∀ x ∈ B, ∀ y ∈ B, num x y ≤ H) (hp : p.Prime)
    (hpn : p ∉ (prodNum B).primeFactors) (hpd : p ^ w ∣ prodDen B) :
    p ^ w < (H ^ B.card) ^ (prodNum B).primeFactors.card := by
  let P := prodNum B
  let Q := prodDen B
  let T := P.primeFactors
  let R := ∏ q ∈ T, q ^ Q.factorization q
  have hQ : 0 < Q := prodDen_pos B
  have hQP : Q < P := prodDen_lt_prodNum hB hm
  have h₁ : P ≤ (H ^ B.card) ^ T.card * R := by
    calc
      P = ∏ q ∈ T, q ^ P.factorization q :=
        Nat.prod_primeFactors_pow_factorization (hQ.trans hQP).ne'
      _ ≤ ∏ q ∈ T, H ^ B.card * q ^ Q.factorization q :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hq =>
          prime_power_bound hB hH hb (Nat.prime_of_mem_primeFactors hq)
      _ = _ := by rw [prod_mul_distrib, prod_const]
  have h₂ : p ^ w * R ≤ Q := by
    apply le_trans _ (prod_prime_parts_le hQ (insert p T))
    rw [prod_insert hpn]
    exact Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hQ.ne').mp hpd))
  apply Nat.lt_of_mul_lt_mul_right (a := Q)
  calc
    p ^ w * Q < p ^ w * P := Nat.mul_lt_mul_of_pos_left hQP (Nat.pow_pos hp.pos)
    _ ≤ p ^ w * ((H ^ B.card) ^ T.card * R) := Nat.mul_le_mul_left _ h₁
    _ = (H ^ B.card) ^ T.card * (p ^ w * R) := mul_left_comm _ _ _
    _ ≤ (H ^ B.card) ^ T.card * Q := Nat.mul_le_mul_left _ h₂

end Erdos126
