import Submission.Interfaces

/-! Deterministic dependent choice. Count incidences with ordered pairs from the
opposite side, counting diagonal pairs as well. -/
namespace EG184.DC
open Finset

private def sq (S : Finset ℕ) := S ×ˢ S

private lemma card_sq (S : Finset ℕ) : (sq S).card = S.card ^ 2 := by simp [sq, pow_two]

private def hits {α : Type*} (U : Finset α) (F : α → Finset ℕ) (p : ℕ × ℕ) :=
  U.filter fun x => p ∈ sq (F x)

/-- An element `x` is hit by exactly `|F x|²` ordered samples. -/
private lemma sum_hits {α : Type*} {U : Finset α} {Y : Finset ℕ} {F : α → Finset ℕ}
    (hF : ∀ x ∈ U, F x ⊆ Y) :
    (∑ p ∈ sq Y, (hits U F p).card) = ∑ x ∈ U, (F x).card ^ 2 := by
  calc
    _ = ∑ x ∈ U, ((sq Y).filter fun p => p ∈ sq (F x)).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x p => p ∈ sq (F x))).symm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      have hs : sq (F x) ⊆ sq Y := product_subset_product (hF x hx) (hF x hx)
      rw [filter_mem_eq_inter, inter_eq_right.mpr hs, card_sq]

/-- If the total number of hits exceeds the sample budget plus the budget for
bad ordered pairs, some sample survives the deletion of all bad first ends. -/
theorem groupOfCount {U Y : Finset ℕ} {F : ℕ → Finset ℕ} {k m : ℕ}
    (hF : ∀ x ∈ U, F x ⊆ Y)
    (hcount : Y.card^2 * m + U.card^2 * k^2 < ∑ x ∈ U, (F x).card^2) :
    ∃ G ⊆ U, m ≤ G.card ∧ ∀ a ∈ G, ∀ b ∈ G, a ≠ b → k ≤ (F a ∩ F b).card := by
  let C (q : ℕ × ℕ) := F q.1 ∩ F q.2
  let B := (sq U).filter fun q => q.1 ≠ q.2 ∧ (C q).card < k
  have hC (q) (hq : q ∈ B) : C q ⊆ Y :=
    inter_subset_left.trans (hF q.1 (mem_product.mp (mem_filter.mp hq).1).1)
  have hbad : (∑ q ∈ B, (C q).card^2) ≤ U.card^2 * k^2 := calc
    _ ≤ ∑ _q ∈ B, k^2 := sum_le_sum fun q hq => Nat.pow_le_pow_left (mem_filter.mp hq).2.2.le _
    _ = B.card * k^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans_eq (card_sq U))
  have hex : ∃ p ∈ sq Y, m + (hits B C p).card ≤ (hits U F p).card := by
    by_contra! hall
    have hsum := sum_le_sum (fun p (hp : p ∈ sq Y) => (hall p hp).le)
    rw [sum_hits hF, sum_add_distrib, sum_hits hC, sum_const, nsmul_eq_mul, card_sq, Nat.cast_id] at hsum
    omega
  obtain ⟨p, _, hp⟩ := hex
  let X := hits U F p
  let R := (hits B C p).image Prod.fst
  have hloss : R.card ≤ (hits B C p).card := card_image_le
  have hleft : X.card ≤ (X \ R).card + R.card := card_le_card_sdiff_add_card
  change m + _ ≤ X.card at hp
  refine ⟨X \ R, sdiff_subset.trans (filter_subset ..), by omega, ?_⟩
  intro a ha b hb hab
  by_contra! hsmall
  obtain ⟨haU, hpa⟩ := mem_filter.mp (mem_sdiff.mp ha).1
  obtain ⟨hbU, hpb⟩ := mem_filter.mp (mem_sdiff.mp hb).1
  have hB : (a,b) ∈ B := mem_filter.mpr ⟨mem_product.mpr ⟨haU, hbU⟩, hab, hsmall⟩
  have hinc : p ∈ sq (C (a,b)) := by
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp hpa
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hpb
    exact mem_product.mpr ⟨mem_inter.mpr ⟨ha₁, hb₁⟩, mem_inter.mpr ⟨ha₂, hb₂⟩⟩
  exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨hB, hinc⟩, rfl⟩)

end EG184.DC
