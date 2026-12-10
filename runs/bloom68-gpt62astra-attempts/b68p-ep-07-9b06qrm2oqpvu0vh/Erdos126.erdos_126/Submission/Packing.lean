import Submission.Energy
import Submission.Charge

/-!
# Bounding the size of a clique with smooth sums

Choose two vertices at maximal projective distance `H`. Every vertex is at
least `H / 2` from one of these anchors. At each far vertex, at least one
prime contributes substantially to the height bound. The energy estimate for
the corresponding residue class bounds the number charged to each prime.
-/

namespace Erdos126

open Finset

/-- If the sums of distinct elements of a positive set are all supported
on `S`, then its size is at most cubic in the number of primes. -/
theorem positive_clique_bound (A S : Finset ℕ) (hsize : 1 < A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 24 * S.card ^ 3 := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hsize
  have hpair : (A ×ˢ A).Nonempty := ⟨(u, v), mem_product.mpr ⟨hu, hv⟩⟩
  obtain ⟨⟨x,y⟩, hxy, hmax⟩ := exists_max_image (A ×ˢ A) (fun z ↦ ht z.1 z.2) hpair
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  let H := ht x y
  have hmax' (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : ht a b ≤ H :=
    hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)
  have h2H : Real.log 2 ≤ H := (log_two_le_ht (hpos _ hu) (hpos _ hv) huv).trans (hmax' _ hu _ hv)
  have hH : 0 < H := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le h2H
  have hS : S.Nonempty := by
    by_contra hempty
    have heq : S = ∅ := not_nonempty_iff_eq_empty.mp hempty
    have hl := ht_le_excess_sum (hpos _ hu) (hpos _ hv) S (hsupp _ hu _ hv huv)
    have hbase := log_two_le_ht (hpos _ hu) (hpos _ hv) huv
    rw [heq] at hl
    simp only [sum_empty, mul_zero] at hl
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).not_ge (hbase.trans hl)
  let L (q : ℕ) := (A ×ˢ A).sup fun z ↦ (z.1 + z.2).factorization q
  have hL (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (q : ℕ) :
      (a+b).factorization q ≤ L q :=
    le_sup (f := fun z : ℕ × ℕ ↦ (z.1 + z.2).factorization q) (b := (a,b)) (mem_product.mpr ⟨ha,hb⟩)
  have hdiag (a : ℕ) (ha : a ∈ A) (q : ℕ) (hq : q ∈ S) :
      ((L q - (2*a).factorization q : ℕ) : ℝ) * Real.log q ≤ 3 * H := by
    obtain ⟨⟨i,j⟩, hij, heq⟩ := exists_mem_eq_sup (A ×ˢ A) hpair (fun z ↦ (z.1+z.2).factorization q)
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    change L q = (i+j).factorization q at heq
    rw [heq]
    exact excess_le_height (hpos _ ha) (hpos _ hi) (hpos _ hj) (hprime _ hq) H h2H
      (hmax' _ hi _ ha) (hmax' _ hj _ ha)
  let e (z b p : ℕ) := (((z+b).factorization p - (2*z).factorization p : ℕ) : ℝ) * Real.log p
  let B (z p : ℕ) := A.filter fun b ↦ z ≠ b ∧ H ≤ 4 * (S.card : ℝ) * e z b p
  have hcard (z : ℕ) (hz : z ∈ A) (p : ℕ) (hp : p ∈ S) : (B z p).card ≤ 12 * S.card^2 := by
    rcases (B z p).eq_empty_or_nonempty with hempty | hne
    · simp [hempty]
    obtain ⟨w, hw, hmin⟩ := exists_min_image (B z p) (fun b ↦ (z+b).factorization p) hne
    let d := (z+w).factorization p
    have hsub : B z p ⊆ A := filter_subset ..
    have hev : H ≤ 4 * (S.card : ℝ) * e z w p := (mem_filter.mp hw).2.2
    have hbnd : ((B z p).card : ℝ) * e z w p ≤ (S.card : ℝ) * (3 * H) := by
      change ((B z p).card : ℝ) * (((d - (2*z).factorization p : ℕ) : ℝ) * Real.log p) ≤ _
      rw [← mul_assoc]
      exact residue_bound (B z p) S L (3*H) p d z hp hprime (fun a ha ↦ hpos _ (hsub ha))
        (fun a ha b hb ↦ hsupp _ (hsub ha) _ (hsub hb))
        (fun a ha b hb _ q _ ↦ hL _ (hsub ha) _ (hsub hb) q)
        (fun a ha ↦ hdiag _ (hsub ha)) (hpos _ hz) (hL _ hz _ (hsub hw) _)
        (fun b hb ↦ ((hprime p hp).pow_dvd_iff_le_factorization
          (Nat.add_pos_left (hpos _ hz) _).ne').mpr (hmin _ hb)) (by positivity)
    have hcancel : ((B z p).card : ℝ) * H ≤ (12 * (S.card : ℝ)^2) * H := calc
      _ ≤ ((B z p).card : ℝ) * (4 * (S.card : ℝ) * e z w p) :=
        mul_le_mul_of_nonneg_left hev (Nat.cast_nonneg _)
      _ = 4 * (S.card : ℝ) * (((B z p).card : ℝ) * e z w p) := by ring
      _ ≤ 4 * (S.card : ℝ) * ((S.card : ℝ) * (3 * H)) := mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hcancel hH)
  have hfar (z : ℕ) (hz : z ∈ A) (b : ℕ) (hb : b ∈ A) (hzb : H ≤ 2 * ht z b) :
      b ∈ S.biUnion (B z) := by
    have hne : z ≠ b := by
      rintro rfl
      rw [ht_self (hpos _ hz), mul_zero] at hzb
      exact hH.not_ge hzb
    obtain ⟨p,hp,hpm⟩ := exists_max_image S (e z b) hS
    have hsum : ∑ q ∈ S, e z b q ≤ (S.card : ℝ) * e z b p := calc
      _ ≤ ∑ _q ∈ S, e z b p := sum_le_sum hpm
      _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hcharge : ht z b ≤ 2 * ∑ q ∈ S, e z b q := ht_le_excess_sum (hpos _ hz) (hpos _ hb) S
      (hsupp _ hz _ hb hne)
    exact mem_biUnion.mpr ⟨p,hp, mem_filter.mpr ⟨hb, hne, by linarith only [hzb,hcharge,hsum]⟩⟩
  have hcover : A ⊆ S.biUnion (B x) ∪ S.biUnion (B y) := by
    intro b hb
    have htr := ht_triangle (a := x) (b := b) (c := y) (hpos _ hx) (hpos _ hb) (hpos _ hy)
    rw [ht_comm b y] at htr
    change H ≤ ht x b + ht y b at htr
    by_cases h : H ≤ 2 * ht x b
    · exact mem_union_left _ (hfar _ hx _ hb h)
    · exact mem_union_right _ (hfar _ hy _ hb (by linarith only [htr,h]))
  have hstar (z : ℕ) (hz : z ∈ A) : (S.biUnion (B z)).card ≤ 12 * S.card^3 := calc
    _ ≤ ∑ p ∈ S, (B z p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, 12 * S.card^2 := sum_le_sum (hcard z hz)
    _ = _ := by simp only [sum_const, smul_eq_mul]; ring
  calc
    A.card ≤ (S.biUnion (B x) ∪ S.biUnion (B y)).card := card_le_card hcover
    _ ≤ (S.biUnion (B x)).card + (S.biUnion (B y)).card := card_union_le ..
    _ ≤ 12 * S.card^3 + 12 * S.card^3 := Nat.add_le_add (hstar _ hx) (hstar _ hy)
    _ = _ := by ring

/-- Removing a possible zero leaves a positive clique supported on the
prime factors of the product of all off-diagonal sums. -/
theorem card_sub_one_le_cube (A : Finset ℕ) (hA : 3 ≤ A.card) :
    A.card - 1 ≤ 24 * ((∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors.card)^3 := by
  let P := ∏ z ∈ A.offDiag, (z.1 + z.2)
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun z hz ↦ by
    have hne := (mem_offDiag.mp hz).2.2
    omega
  have hpred : A.card - 1 ≤ (A.erase 0).card := pred_card_le_card_erase
  refine hpred.trans (positive_clique_bound (A.erase 0) P.primeFactors (by omega) ?_
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) ?_)
  · exact fun a ha ↦ Nat.pos_of_ne_zero (mem_erase.mp ha).1
  · intro a ha b hb hab
    have hmem : (a,b) ∈ A.offDiag := mem_offDiag.mpr ⟨(mem_erase.mp ha).2, (mem_erase.mp hb).2, hab⟩
    exact Nat.primeFactors_mono (dvd_prod_of_mem (fun z : ℕ × ℕ ↦ z.1 + z.2) hmem) hP

end Erdos126
