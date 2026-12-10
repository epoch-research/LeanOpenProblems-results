import Submission.Interfaces

/-! The high-vertex side of a maximum cut. -/
namespace EG184.DC
open Finset

private def across (E : Edges) (A B : Finset ℕ) : ℕ := ∑ a ∈ A, (nbr B E a).card

private lemma across_comm (E : Edges) (A B : Finset ℕ) : across E A B = across E B A := by
  calc
    across E A B = ∑ b ∈ B, (A.filter fun a => s(a,b) ∈ E).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => s(a,b) ∈ E)
    _ = across E B A := by
      apply sum_congr rfl
      intro b _
      apply congrArg Finset.card
      apply filter_congr
      intro a _
      rw [Sym2.eq_swap (a := a) (b := b)]

private lemma across_insert (E : Edges) {A : Finset ℕ} (B : Finset ℕ) {x : ℕ} (hx : x ∉ A) :
    across E (insert x A) B = (nbr B E x).card + across E A B := by simp [across, hx]

/-- Moving `x` alone cannot improve a maximum cut. -/
private lemma cut_degree {V A B : Finset ℕ} {E : Edges} (hE : On V E)
    (hd : Disjoint A B) (hu : A ∪ B = V)
    (hm : ∀ S T, Disjoint S T → S ∪ T = V → across E S T ≤ across E A B)
    {x : ℕ} (hx : x ∈ A) : (nbr V E x).card ≤ 2 * (nbr B E x).card := by
  have hxB : x ∉ B := disjoint_left.mp hd hx
  have hmove := hm (A.erase x) (insert x B) ((disjoint_insert_erase hxB).mpr hd)
    (by rw [← insert_union_comm, insert_erase hx, hu])
  have hold := across_insert E B (notMem_erase x A)
  rw [insert_erase hx] at hold
  rw [across_comm E (A.erase x), across_insert E _ hxB, across_comm E B (A.erase x), hold] at hmove
  have hloop : x ∉ nbr A E x := fun h => (hE (mem_nbr.mp h).2).2.2 rfl
  have he : nbr (A.erase x) E x = nbr A E x := by
    unfold nbr
    rw [filter_erase]
    exact erase_eq_of_notMem hloop
  rw [he] at hmove
  have hpart : (nbr V E x).card = (nbr A E x).card + (nbr B E x).card := by
    rw [← hu, nbr, filter_union, card_union_of_disjoint
      (hd.mono (filter_subset ..) (filter_subset ..))]
    rfl
  omega

/-- A side containing at least half of `H`, with at least half of each of its
vertices' neighbors on the other side. -/
theorem cutSide {V H : Finset ℕ} {E : Edges} (hE : On V E) (hH : H ⊆ V) :
    ∃ X₀ ⊆ H, ∃ Y ⊆ V, Disjoint X₀ Y ∧ H.card ≤ 2 * X₀.card ∧
      ∀ x ∈ X₀, (nbr V E x).card ≤ 2 * (nbr Y E x).card := by
  obtain ⟨A, hAV, hmax⟩ := V.powerset.exists_max_image (fun S => across E S (V \ S))
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  replace hAV := mem_powerset.mp hAV
  let B := V \ A
  have hu : A ∪ B = V := union_sdiff_of_subset hAV
  have hd : Disjoint A B := disjoint_sdiff
  have hm (S T : Finset ℕ) (hd' : Disjoint S T) (hu' : S ∪ T = V) :
      across E S T ≤ across E A B := by
    have hs : S ⊆ V := hu' ▸ subset_union_left
    have ht : V \ S = T := by rw [← hu', union_sdiff_cancel_left hd']
    simpa only [ht] using hmax S (mem_powerset.mpr hs)
  have heq : (H ∩ A) ∪ (H ∩ B) = H := by
    rw [← inter_union_distrib_left, hu, inter_eq_left.mpr hH]
  have hc := card_union_le (H ∩ A) (H ∩ B)
  rw [heq] at hc
  rcases le_total (H ∩ B).card (H ∩ A).card with ha | hb
  · refine ⟨H ∩ A, inter_subset_left, B, sdiff_subset, hd.mono_left inter_subset_right,
      by omega, fun _ hx => cut_degree hE hd hu hm (mem_inter.mp hx).2⟩
  · have hm' (S T : Finset ℕ) (h : Disjoint S T) (k : S ∪ T = V) : across E S T ≤ across E B A :=
      (hm S T h k).trans_eq (across_comm E A B)
    refine ⟨H ∩ B, inter_subset_left, A, hAV, hd.symm.mono_left inter_subset_right,
      by omega, fun _ hx => cut_degree hE hd.symm ((union_comm B A).trans hu) hm' (mem_inter.mp hx).2⟩

end EG184.DC
