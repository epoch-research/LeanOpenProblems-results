import Submission.Shrink

/-! # Counting moduli at the uppermost 13-adic level -/

namespace Erdos7.Family
open Finset
attribute [local instance] finiteIndex

/-- Each top modulus produces a different divisor below the top level.
Only the unit can be absent from the system. -/
theorem Minimal.count {F : Family} (h : F.Minimal) : 25 ≤ Fintype.card F.ι := by
  classical
  have hp : Nat.Prime 13 := by decide
  obtain ⟨i,hi⟩ := h.first_five 13 hp (by decide) le_rfl
  have hd : 13 ∣ F.lcm := hi ▸ dvd_lcm i
  let S := F.top 13
  let g (j : F.ι) := F.m j / 13
  have hm (j : F.ι) (hj : j ∈ S) : 13 * g j = F.m j := by
    apply Nat.mul_div_cancel'
    by_contra hn
    apply (mem_filter.mp hj).2
    apply (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' hd]
    exact dvd_lcm j
  have hl (j : F.ι) (hj : j ∈ S) : g j ∣ F.lcm / 13 := by
    rw [Nat.dvd_div_iff_mul_dvd hd, hm j hj]
    exact dvd_lcm j
  have hin : Set.InjOn g S := by
    intro j hj k hk he
    exact F.inj (by rw [← hm j hj, ← hm k hk, he])
  have hdis : Disjoint (S.image F.m) (S.image g) := by
    apply disjoint_left.mpr
    intro n h1 h2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h1
    obtain ⟨k,hk,he⟩ := mem_image.mp h2
    exact (mem_filter.mp hj).2 (he ▸ hl k hk)
  have hs : S.image F.m ∪ S.image g ⊆ insert 1 (univ.image F.m) := by
    intro n hn
    rcases mem_union.mp hn with hn|hn
    · exact mem_insert_of_mem (image_mono F.m (subset_univ S) hn)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    by_cases hu : g j = 1
    · exact mem_insert.mpr (Or.inl hu)
    have hp' := F.large j
    have he := hm j hj
    have hv : g j ∣ F.m j := ⟨13, by rw [mul_comm, he]⟩
    obtain ⟨k,hk⟩ := h.divisor j (show 1 < g j by omega) hv
    exact mem_insert_of_mem (mem_image.mpr ⟨k,mem_univ _,hk⟩)
  have hb := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_union_of_disjoint hdis, card_image_of_injective _ F.inj,
    card_image_of_injOn hin, card_image_of_injective _ F.inj, card_univ] at hb
  have ht : 13 ≤ S.card := h.top_count hp hd
  omega

end Erdos7.Family
