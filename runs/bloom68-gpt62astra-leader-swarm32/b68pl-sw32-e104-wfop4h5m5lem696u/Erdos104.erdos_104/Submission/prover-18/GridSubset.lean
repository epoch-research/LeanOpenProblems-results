import Submission.GridIncidence

/-! # A polynomial cell penalty for incidence bounds

A heavy trace is assigned a subset with `D+1` marked points; no other trace
can share that tag.  This makes the penalty a polynomial in the number of
points in each cell when the intersection bound `D` is fixed.
-/
namespace Erdos104
open Finset
variable {α κ ι : Type*}
open private gridBlock gridBlock_card_le from Submission.GridIncidence

theorem gridIncidence_subset_bound [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (C : Finset κ) (blocks : Finset ι) (block : α → ι)
    (trace : κ → Finset α) (D B T : ℕ)
    (hblocks : ∀ p ∈ P, block p ∈ blocks)
    (hsize : ∀ i ∈ blocks, (P.filter (block · = i)).card ≤ B)
    (htrace : ∀ c ∈ C, trace c ⊆ P)
    (htouch : ∀ c ∈ C, ((trace c).image block).card ≤ T)
    (hpair : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ((trace c) ∩ (trace d)).card ≤ D) :
    ∑ c ∈ C, (trace c).card ≤ C.card * T * D + blocks.card * (B ^ (D+1) * B) := by
  classical
  let S (i : ι) (c : κ) := (trace c).filter (block · = i)
  let Q (i : ι) := P.filter (block · = i)
  have hSsub : ∀ i c, c ∈ C → S i c ⊆ Q i := by
    intro i c hc p hp
    rw [mem_filter] at hp ⊢
    exact ⟨htrace c hc hp.1, hp.2⟩
  have hheavy (i : ι) : (C.filter (fun c ↦ D < (S i c).card)).card ≤ (Q i).card ^ (D+1) := by
    let E := C.filter fun c ↦ D < (S i c).card
    let mark (c : κ) : Finset α :=
      if h : D+1 ≤ (S i c).card then (exists_subset_card_eq h).choose else ∅
    have hm {c : κ} (hc : c ∈ E) : mark c ⊆ S i c ∧ (mark c).card = D+1 := by
      have h : D+1 ≤ (S i c).card := (mem_filter.mp hc).2
      simpa only [mark, dif_pos h] using (exists_subset_card_eq h).choose_spec
    calc
      E.card ≤ ((Q i).powersetCard (D+1)).card := by
        apply card_le_card_of_injOn mark
        · intro c hc
          exact mem_powersetCard.mpr ⟨(hm hc).1.trans (hSsub i c (mem_filter.mp hc).1), (hm hc).2⟩
        · intro c hc d hd he
          by_contra hne
          have hsub : mark c ⊆ trace c ∩ trace d := by
            intro p hp
            exact mem_inter.mpr ⟨(mem_filter.mp ((hm hc).1 hp)).1,
              (mem_filter.mp ((hm hd).1 (he ▸ hp))).1⟩
          have hle := (card_le_card hsub).trans (hpair _ (mem_filter.mp hc).1 _ (mem_filter.mp hd).1 hne)
          rw [(hm hc).2] at hle
          omega
      _ ≤ _ := by rw [card_powersetCard]; exact Nat.choose_le_pow _ _
  have hsmall : ∀ c ∈ C, (∑ i ∈ blocks, if D < (S i c).card then 0 else (S i c).card) ≤ T * D := by
    intro c hc
    let I := (trace c).image block
    calc
      _ ≤ ∑ i ∈ blocks, (if i ∈ I then D else 0) := by
        apply sum_le_sum; intro i _
        by_cases hi : i ∈ I
        · split_ifs <;> omega
        · have hno : S i c = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            exact hi (mem_image.mpr ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
          simp [hi, hno]
      _ = (blocks.filter (· ∈ I)).card * D := by rw [← sum_filter]; simp
      _ ≤ T * D := by
        have hle : blocks.filter (· ∈ I) ⊆ I := fun _ hi ↦ (mem_filter.mp hi).2
        exact Nat.mul_le_mul_right D ((card_le_card hle).trans (htouch c hc))
  have hlarge (i : ι) (hi : i ∈ blocks) :
      (∑ c ∈ C, if D < (S i c).card then (S i c).card else 0) ≤ B ^ (D+1) * B := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ _c ∈ C.filter (fun c ↦ D < (S i c).card), B := by
        apply sum_le_sum; intro c hc
        exact (card_le_card (hSsub i c (mem_filter.mp hc).1)).trans (hsize i hi)
      _ = (C.filter (fun c ↦ D < (S i c).card)).card * B := by simp
      _ ≤ _ := Nat.mul_le_mul_right B ((hheavy i).trans (Nat.pow_le_pow_left (hsize i hi) (D+1)))
  calc
    _ = ∑ c ∈ C, ∑ i ∈ blocks, (S i c).card := by
      apply sum_congr rfl; intro c hc
      exact card_eq_sum_card_fiberwise (fun p hp ↦ hblocks p (htrace c hc hp))
    _ = ∑ c ∈ C, ∑ i ∈ blocks,
          ((if D < (S i c).card then 0 else (S i c).card) +
           (if D < (S i c).card then (S i c).card else 0)) := by
      apply sum_congr rfl; intro c _; apply sum_congr rfl; intro i _; split_ifs <;> simp
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := C) (t := blocks) (f := fun c i ↦ if D < (S i c).card then (S i c).card else 0)]
      apply add_le_add
      · simpa [mul_assoc] using sum_le_sum hsmall
      · simpa using sum_le_sum hlarge

theorem gridIncidence_rank_subset_bound
    (n b : ℕ) (hb : 0 < b) (C : Finset κ) (trace : κ → Finset (ℕ × ℕ)) (D L : ℕ)
    (hcoord : ∀ c ∈ C, ∀ p ∈ trace c, p.1 < n ∧ p.2 < n)
    (hcover : ∀ c ∈ C, ∃ U : Finset (Finset (ℕ × ℕ)), U.card ≤ L ∧ trace c ⊆ U.biUnion id ∧
      ∀ S ∈ U, S ⊆ trace c ∧ gridChain S)
    (hpair : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ((trace c) ∩ (trace d)).card ≤ D) :
    ∑ c ∈ C, (trace c).card ≤ C.card * (L * (2 * (n / b + 1))) * D +
      (n / b + 1)^2 * ((b^2)^(D+1) * b^2) := by
  classical
  let q := n / b + 1
  let P := range n ×ˢ range n
  let blocks := range q ×ˢ range q
  have hq (x : ℕ) (h : x < n) : x / b < q := Nat.lt_succ_of_le (Nat.div_le_div_right h.le)
  have hblocks : ∀ p ∈ P, gridBlock b p ∈ blocks := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨mem_range.mpr (hq _ (mem_range.mp h1)), mem_range.mpr (hq _ (mem_range.mp h2))⟩
  have hsize : ∀ i ∈ blocks, (P.filter (gridBlock b · = i)).card ≤ b^2 := by
    intro i _
    calc
      _ ≤ (range b ×ˢ range b).card := by
        apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ (p.1 % b, p.2 % b))
        · intro p hp
          exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb), mem_range.mpr (Nat.mod_lt _ hb)⟩
        · intro p hp r hr he
          have h := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          have e1 := congrArg Prod.fst he; have e2 := congrArg Prod.snd he
          dsimp [gridBlock] at h1 h2 e1 e2
          exact Prod.ext
            (by rw [← Nat.div_add_mod p.1 b, ← Nat.div_add_mod r.1 b, h1, e1])
            (by rw [← Nat.div_add_mod p.2 b, ← Nat.div_add_mod r.2 b, h2, e2])
      _ = _ := by simp [sq]
  have htrace : ∀ c ∈ C, trace c ⊆ P := by
    intro c hc p hp
    exact mem_product.mpr ⟨mem_range.mpr (hcoord c hc p hp).1, mem_range.mpr (hcoord c hc p hp).2⟩
  have htouch : ∀ c ∈ C, ((trace c).image (gridBlock b)).card ≤ L * (2*q) := by
    intro c hc
    obtain ⟨U,hL,hU,spec⟩ := hcover c hc
    calc
      _ ≤ (U.biUnion fun S ↦ S.image (gridBlock b)).card := by
        apply card_le_card
        intro i hi
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        obtain ⟨S,hS,hpS⟩ := mem_biUnion.mp (hU hp)
        exact mem_biUnion.mpr ⟨S, hS, mem_image_of_mem _ hpS⟩
      _ ≤ ∑ S ∈ U, (S.image (gridBlock b)).card := card_biUnion_le
      _ ≤ U.card * (2*q) := by
        apply sum_le_card_nsmul U _ (2*q)
        intro S hS
        exact gridBlock_card_le hb (fun p hp ↦ hcoord c hc p ((spec S hS).1 hp)) (spec S hS).2
      _ ≤ _ := Nat.mul_le_mul_right _ hL
  simpa [blocks, q, Nat.pow_two] using
    gridIncidence_subset_bound P C blocks (gridBlock b) trace D (b^2) (L*(2*q)) hblocks hsize htrace htouch hpair

end Erdos104
