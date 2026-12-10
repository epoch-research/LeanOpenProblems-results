import Submission.PathMass

/-! Light path families and endpoint fibres obstructed by a small vertex set. -/

namespace Erdos571.PathCount

open Finset SimpleGraph

/-- Taking a subfamily preserves all slice multiplicity bounds. -/
theorem Light.mono {V : Type} {w b L : ℕ} {Q P : Finset (Tuple V w)}
    (hQP : Q ⊆ P) (hP : Light P b L) : Light Q b L := by
  classical
  intro s l h hl e
  exact (card_le_card (filter_subset_filter _ (image_subset_image hQP))).trans (hP s l h hl e)

open scoped Classical in
/-- Restricting all paths to one segment preserves lightness, since any further slice
is already a slice of the original family at the shifted offset. -/
theorem Light.segment {V : Type} {w : ℕ} {P : Finset (Tuple V w)} {b L : ℕ}
    (hP : Light P b L) (s l : ℕ) (h : s + l ≤ w) :
    Light (P.image (fun p ↦ segment p s l h)) b L := by
  intro i r hir hr e
  simpa only [image_image, Function.comp_def, segment_segment] using
    hP (s + i) r (by omega) hr e

alias light_segment := Light.segment

open scoped Classical in
/-- A subfamily whose slices have fixed endpoints contributes at most `L` such slices. -/
private theorem card_segment_image_le {V : Type} {w b L : ℕ} {Q S : Finset (Tuple V w)}
    (hl : Light Q b L) (hS : S ⊆ Q) (s l : ℕ) (h : s + l ≤ w) (hlb : l ≤ b) (e : V × V)
    (he : ∀ p ∈ S, endpoints (segment p s l h) = e) :
    (S.image (fun p ↦ segment p s l h)).card ≤ L := by
  refine (card_le_card ?_).trans (hl s l h hlb e)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  exact mem_filter.mpr ⟨mem_image_of_mem _ (hS hp), he p hp⟩

open scoped Classical in
/-- Pinning an interior coordinate fixes the endpoints of both halves of the path. -/
private theorem card_at_hit_le {V : Type} {j L : ℕ} {Q : Finset (Tuple V j)}
    (hl : Light Q (j - 1) L) (e : V × V) (z : V) (i : Fin (j + 1))
    (h₀ : 0 < i.val) (hi : i.val < j) :
    (Q.filter (fun p ↦ endpoints p = e ∧ p i = z)).card ≤ L ^ 2 := by
  let S := Q.filter (fun p ↦ endpoints p = e ∧ p i = z)
  have hS : S ⊆ Q := filter_subset ..
  rw [pow_two]
  apply split_card_le S i.val hi.le
  · refine card_segment_image_le hl hS 0 i.val (by omega) (by omega) (e.1, z) ?_
    intro p hp
    obtain ⟨_, hep, hz⟩ := mem_filter.mp hp
    simp only [endpoints_segment, Nat.zero_add]
    have hfirst := congrArg Prod.fst hep
    exact Prod.ext hfirst hz
  · refine card_segment_image_le hl hS i.val (j - i.val) (by omega) (by omega) (z, e.2) ?_
    intro p hp
    obtain ⟨_, hep, hz⟩ := mem_filter.mp hp
    simp only [endpoints_segment, show i.val + (j - i.val) = j by omega]
    have hlast := congrArg Prod.snd hep
    exact Prod.ext hz hlast

open scoped Classical in
/-- If the endpoints are not clear, a small blocking set hits every path in their fibre.
Each choice of hit vertex and interior position accounts for at most `L²` paths. -/
theorem card_small_fiber {V : Type} [Fintype V] {G : SimpleGraph V} {j M L : ℕ}
    (hj : 2 ≤ j) {Q : Finset (Tuple V j)} (hQ : Q ⊆ paths G j) (hl : Light Q (j - 1) L)
    (e : V × V) (he : ¬ Clear G j M e.1 e.2) :
    (Q.filter (fun p ↦ endpoints p = e)).card ≤ M * (j + 1) * L ^ 2 := by
  unfold Clear at he
  push Not at he
  obtain ⟨Z, hZ, hits⟩ := he
  have hlast : j - 1 < j := Nat.sub_one_lt_of_lt (zero_lt_two.trans_le hj)
  let I := (univ : Finset (Fin (j + 1))).filter (fun i ↦ 0 < i.val ∧ i.val ≤ j - 1)
  let S (zi : V × Fin (j + 1)) := Q.filter (fun p ↦ endpoints p = e ∧ p zi.2 = zi.1)
  have cover : Q.filter (fun p ↦ endpoints p = e) ⊆ (Z ×ˢ I).biUnion S := by
    intro p hp
    obtain ⟨hpQ, hpe⟩ := mem_filter.mp hp
    obtain ⟨i, hi₀, hi, hpi⟩ := hits p (hQ hpQ) hpe
    have hiI : i ∈ I := mem_filter.mpr ⟨mem_univ i, hi₀, Nat.le_sub_one_of_lt hi⟩
    exact mem_biUnion.mpr ⟨(p i, i), mem_product.mpr ⟨hpi, hiI⟩, mem_filter.mpr ⟨hpQ, hpe, rfl⟩⟩
  have hI : I.card ≤ j + 1 := calc
    _ ≤ (univ : Finset (Fin (j + 1))).card := card_filter_le ..
    _ = _ := by simp
  calc
    _ ≤ ((Z ×ˢ I).biUnion S).card := card_le_card cover
    _ ≤ (Z ×ˢ I).card * L ^ 2 := by
      refine card_biUnion_le_card_mul _ _ _ ?_
      rintro ⟨z, i⟩ hzi
      obtain ⟨hi₀, hi⟩ := (mem_filter.mp (mem_product.mp hzi).2).2
      exact card_at_hit_le hl e z i hi₀ (hi.trans_lt hlast)
    _ ≤ M * (j + 1) * L ^ 2 := by
      rw [card_product]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hZ hI)

end Erdos571.PathCount
