import Submission.Interfaces

/-! Dependent random choice with two samples, expressed entirely by counting finite sets. -/
namespace EG184.BlockProof
open Finset

/-- Members of `X` hit by both coordinates of an ordered sample. -/
private def sampled {α : Type*} (X : Finset α) (N : α → Finset ℕ) (p : ℕ × ℕ) : Finset α :=
  X.filter fun x => p.1 ∈ N x ∧ p.2 ∈ N x

private lemma mem_sampled {α : Type*} {X : Finset α} {N : α → Finset ℕ} {p : ℕ × ℕ} {x : α} :
    x ∈ sampled X N p ↔ x ∈ X ∧ p.1 ∈ N x ∧ p.2 ∈ N x := mem_filter

/-- For each member there are exactly `|(A ∩ N x)|²` successful ordered samples. -/
private lemma sample_count {α : Type*} (A : Finset ℕ) (X : Finset α) (N : α → Finset ℕ) :
    ∑ p ∈ (A ×ˢ A), (sampled X N p).card = ∑ x ∈ X, (A ∩ N x).card^2 := by
  classical
  let r (x : α) (p : ℕ × ℕ) := p.1 ∈ N x ∧ p.2 ∈ N x
  have up (x : α) : ((A ×ˢ A)).bipartiteAbove r x = ((A ∩ N x) ×ˢ (A ∩ N x)) := by
    ext ⟨a,b⟩
    simp [r, and_assoc, and_left_comm]
  calc
    _ = ∑ x ∈ X, (((A ×ˢ A)).bipartiteAbove r x).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ = _ := by simp only [up, card_product, sq]

/-- The numerical deduction from the two counts.  The bad-pair error costs at most
`96*k^22`, at most half the ambient size. -/
private lemma block_estimate {k u m s : ℕ} (hk : 192 ≤ k) (hu : k^40 ≤ u)
    (hs : u ≤ 24*s) (h : s*u^2 ≤ (2*k)^2 * (u^2 * (m + k^20))) : u ≤ k^3*m := by
  have hk0 : 0 < k := by omega
  have hu0 : 0 < u := lt_of_lt_of_le (pow_pos hk0 _) hu
  have hh : u * u^2 ≤ (96 * k^2 * (m+k^20)) * u^2 := calc
    _ ≤ (24*s)*u^2 := Nat.mul_le_mul_right _ hs
    _ = 24*(s*u^2) := by ring
    _ ≤ 24*((2*k)^2 * (u^2 * (m + k^20))) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
  have havg := Nat.le_of_mul_le_mul_right hh (pow_pos hu0 _)
  have havg' : u ≤ 96*k^2*m + 96*k^22 := calc
    _ ≤ 96*k^2*(m+k^20) := havg
    _ = _ := by ring
  have herr : 192*k^22 ≤ u := calc
    _ ≤ k*k^22 := Nat.mul_le_mul_right _ hk
    _ = k^23 := by ring
    _ ≤ k^40 := Nat.pow_le_pow_right hk0 (by decide : 23 ≤ 40)
    _ ≤ _ := hu
  calc
    u ≤ 2*(96*k^2*m) := by omega
    _ = (192*k^2)*m := by ring
    _ ≤ (k*k^2)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
    _ = _ := by ring

/-- Extract a single large block from any still-large set of candidates. -/
theorem one_block {E : Edges} {A S : Finset ℕ} {u k : ℕ}
    (hk : 192 ≤ k) (hu : k^40 ≤ u) (ha : A.card ≤ u) (hs : S.card ≤ u)
    (hsize : u ≤ 24 * S.card) (hd : ∀ x ∈ S, u ≤ (2*k) * (A ∩ nb E x).card) :
    ∃ B ⊆ S, u ≤ k^3 * B.card ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      k^10 ≤ ((A ∩ nb E x) ∩ nb E y).card := by
  classical
  let P := (A ×ˢ A)
  let N (q : ℕ × ℕ) := nb E q.1 ∩ nb E q.2
  let Q := ((S ×ˢ S)).filter fun q => (A ∩ N q).card < k^10
  let C := sampled S (nb E)
  let D := sampled Q N
  -- The bad pairs are ordered: removing first coordinates already removes
  -- every endpoint of a surviving bad pair.
  let G (p : ℕ × ℕ) := C p \ (D p).image Prod.fst
  have hQ : Q.card ≤ u^2 := calc
    _ ≤ ((S ×ˢ S)).card := card_filter_le _ _
    _ = S.card^2 := by rw [card_product, sq]
    _ ≤ _ := Nat.pow_le_pow_left hs _
  have hP : P.card ≤ u^2 := by
    simpa only [P, card_product, sq] using Nat.pow_le_pow_left ha 2
  have hC : S.card * u^2 ≤ (2*k)^2 * ∑ p ∈ P, (C p).card := calc
    _ = ∑ _x ∈ S, u^2 := by simp
    _ ≤ ∑ x ∈ S, (2*k)^2 * (A ∩ nb E x).card^2 := by
      apply sum_le_sum
      intro x hx
      simpa only [mul_pow] using Nat.pow_le_pow_left (hd x hx) 2
    _ = _ := by rw [← mul_sum, sample_count]
  have hD : ∑ p ∈ P, (D p).card ≤ u^2 * k^20 := calc
    _ = ∑ q ∈ Q, (A ∩ N q).card^2 := sample_count _ _ _
    _ ≤ ∑ _q ∈ Q, (k^10)^2 := by
      apply sum_le_sum
      intro q hq
      exact Nat.pow_le_pow_left (mem_filter.mp hq).2.le 2
    _ = Q.card * k^20 := by simp [← pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hQ
  have hA : A.Nonempty := by
    have hu0 : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < k) _) hu
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hu0.trans_le hsize))
    exact (card_pos.mp (Nat.pos_of_mul_pos_left (hu0.trans_le (hd x hx)))).mono inter_subset_left
  obtain ⟨p, _, hbest⟩ := exists_max_image P (fun p => (G p).card) (hA.product hA)
  have hsplit (q) : (C q).card ≤ (G q).card + (D q).card :=
    (card_le_card_sdiff_add_card (s := C q) (t := (D q).image Prod.fst)).trans
      (Nat.add_le_add_left card_image_le _)
  have bound : ∑ q ∈ P, (C q).card ≤ u^2 * ((G p).card + k^20) := calc
    _ ≤ ∑ q ∈ P, ((G p).card + (D q).card) :=
      sum_le_sum fun q hq => (hsplit q).trans (Nat.add_le_add_right (hbest q hq) _)
    _ = P.card * (G p).card + ∑ q ∈ P, (D q).card := by rw [sum_add_distrib]; simp
    _ ≤ u^2 * (G p).card + u^2 * k^20 := Nat.add_le_add (Nat.mul_le_mul_right _ hP) hD
    _ = _ := (Nat.mul_add ..).symm
  refine ⟨G p, fun x hx => (mem_sampled.mp (mem_sdiff.mp hx).1).1,
    block_estimate hk hu hsize (hC.trans (Nat.mul_le_mul_left _ bound)), ?_⟩
  intro x hx y hy _
  by_contra! hbad
  obtain ⟨hxC, hxkeep⟩ := mem_sdiff.mp hx
  obtain ⟨hxS, hxa, hxb⟩ := mem_sampled.mp hxC
  obtain ⟨hyS, hya, hyb⟩ := mem_sampled.mp (mem_sdiff.mp hy).1
  have hq : (x,y) ∈ Q := mem_filter.mpr ⟨mem_product.mpr ⟨hxS,hyS⟩,
    by simpa only [N, Finset.inter_assoc] using hbad⟩
  have hsurv : (x,y) ∈ D p := mem_sampled.mpr ⟨hq, mem_inter.mpr ⟨hxa,hya⟩,
    mem_inter.mpr ⟨hxb,hyb⟩⟩
  exact hxkeep (mem_image.mpr ⟨(x,y), hsurv, rfl⟩)

end EG184.BlockProof
