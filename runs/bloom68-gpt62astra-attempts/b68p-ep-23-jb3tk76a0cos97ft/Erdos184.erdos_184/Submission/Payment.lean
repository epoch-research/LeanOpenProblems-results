import Submission.Payment.Color

/-! # Payment of the deferred boundary

Group the surviving outside ports by color. The witness sets used for different
colors can overlap, but an edge on the boundary has only one outside endpoint.
Thus all color payments can be packed together. The total order charged for their
primary path partitions is at most `|D'| + r * |S| ≤ 2n`. -/

noncomputable section
open SimpleGraph Finset
namespace EG
universe u
namespace Payment
variable {V : Type u} {G : SimpleGraph V}

open Classical in
/-- Different external classes have disjoint boundaries, even with the same pool. -/
private lemma boundary_sep {D D' S : Finset V} (hd : Disjoint D D') (hs : Disjoint D S) :
    Disjoint (image₂ Sym2.mk D S) (image₂ Sym2.mk D' S) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨x, hx, y, _, rfl⟩ := mem_image₂.mp he
  obtain ⟨a, ha, b, hb, hab⟩ := mem_image₂.mp he'
  rcases Sym2.eq_iff.mp hab with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact disjoint_left.mp hd hx ha
  · exact disjoint_left.mp hs hx hb

open Classical in
/-- Collect a family of packs with disjoint used sets. -/
private lemma collect {ι : Type*} [Fintype ι] (C : ι → Pack G)
    (sep : ∀ i j, i ≠ j → Disjoint (C i).used (C j).used) :
    ∃ Q : Pack G, Q.used = univ.biUnion (fun i => (C i).used) ∧
      Q.parts.card ≤ ∑ i, (C i).parts.card := by
  let Q : Pack G := {
    parts := univ.biUnion (fun i => (C i).parts)
    good := by
      intro s hs
      obtain ⟨i, _, hs⟩ := mem_biUnion.mp hs
      exact (C i).good s hs
    sep := by
      intro s hs t ht hst
      obtain ⟨i, _, hs⟩ := mem_biUnion.mp hs
      obtain ⟨j, _, ht⟩ := mem_biUnion.mp ht
      by_cases hij : i = j
      · subst j; exact (C i).sep hs ht hst
      · exact (sep i j hij).mono (subset_biUnion_of_mem id hs) (subset_biUnion_of_mem id ht) }
  exact ⟨Q, biUnion_biUnion .., card_biUnion_le⟩

private lemma repeated_pool_le {m r s n : ℕ} (hm : 0 < m) (hr : r ≤ m^7100)
    (hs : s ≤ m^985000) (hn : m^1000000 ≤ n) : r * s ≤ n := calc
  _ ≤ m^7100 * m^985000 := Nat.mul_le_mul hr hs
  _ = m^(7100+985000) := (pow_add ..).symm
  _ ≤ m^1000000 := pow_le_pow_right₀ hm (by decide : 7100+985000 ≤ 1000000)
  _ ≤ _ := hn

end Payment

open Payment in
/-- Extend the original packing to cover all edges at the nonsaturated surviving
ports. Besides the old pieces, at most `12n` interval pieces and `513n` single
witness edges are needed. -/
theorem pay_claim : PayClaim.{u} := by
  classical
  intro cap V _ G A m T J hm hn D' hD' P hout hfree
  let X (i : Fin T.r) := D'.filter fun x => T.col x = i.val
  have hXD (i : Fin T.r) : X i ⊆ D' := filter_subset ..
  have hXS (i : Fin T.r) : Disjoint (X i) J.S := Finset.disjoint_left.mpr fun _ hx =>
    (mem_sdiff.mp (hD' (hXD i hx))).2
  have pay (i : Fin T.r) := pay_color cap P (X i) J.S (T.wit i) (hXS i)
    (fun z hz => J.incl_bin i i.isLt z (T.wit_bin i i.isLt z hz)) (T.wit_card i i.isLt)
    (by
      intro x hx z hz
      exact T.wit_adj x (mem_sdiff.mp (hD' (hXD i hx))).1 z (by rwa [(mem_filter.mp hx).2]))
    (by
      intro x hx z hz
      exact hfree x (hXD i hx) z (by rwa [(mem_filter.mp hx).2]))
  choose C Y hYsub hY hcost hused hcov using pay
  have sep (i j : Fin T.r) (hne : i ≠ j) : Disjoint (C i).used (C j).used := by
    apply Disjoint.mono ((hused i).trans sdiff_subset) ((hused j).trans sdiff_subset)
    apply boundary_sep _ (hXS i)
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      hne (Fin.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  obtain ⟨Q, hQU, hQcost⟩ := collect C sep
  have hPQ : Disjoint P.used Q.used := by
    rw [hQU, disjoint_biUnion_right]
    exact fun i _ => disjoint_sdiff.mono_right (hused i)
  -- The port charge occurs once per vertex, and the pool charge once per color.
  have mass : (∑ i, (X i).card) = D'.card := calc
    _ = ∑ j ∈ range T.r, (D'.filter fun x => T.col x = j).card := Fin.sum_univ_eq_sum_range _ _
    _ = _ := (card_eq_sum_card_fiberwise (f := T.col) (fun x hx =>
      mem_range.mpr (T.lt_col x (mem_sdiff.mp (hD' hx)).1))).symm
  have total : (∑ i, ((X i).card + J.S.card)) ≤ 2 * Fintype.card V := by
    have hs := repeated_pool_le (by omega : 0 < m) T.rc J.smallS hn
    have hports := D'.card_le_univ
    rw [sum_add_distrib, mass]
    simpa using (show D'.card + T.r * J.S.card ≤ 2 * Fintype.card V by omega)
  let bad := univ.biUnion Y
  have hbad : bad ⊆ D' := biUnion_subset.mpr fun i _ => (hYsub i).trans (hXD i)
  refine ⟨P.join Q hPQ, D' \ bad, sdiff_subset, ?_, ?_, ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self hbad]
    calc
      256 * bad.card ≤ 256 * ∑ i, (Y i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, 256 * (Y i).card := mul_sum ..
      _ ≤ ∑ i, 4 * ((X i).card + J.S.card) := sum_le_sum fun i _ => hY i
      _ = 4 * ∑ i, ((X i).card + J.S.card) := (mul_sum ..).symm
      _ ≤ _ := by omega
  · apply (Pack.card_join ..).trans
    apply Nat.add_le_add_left
    calc
      Q.parts.card ≤ ∑ i, (C i).parts.card := hQcost
      _ ≤ ∑ i, (6 * ((X i).card + J.S.card) + 513 * (X i).card) := sum_le_sum fun i _ => hcost i
      _ = 6 * (∑ i, ((X i).card + J.S.card)) + 513 * D'.card := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass]
      _ ≤ _ := by have := D'.card_le_univ; omega
  · intro x hx y hxy
    obtain ⟨hxD', hxBad⟩ := mem_sdiff.mp hx
    rw [Pack.used_join, hQU]
    by_cases hy : y ∈ J.S
    · let i : Fin T.r := ⟨T.col x, T.lt_col x (mem_sdiff.mp (hD' hxD')).1⟩
      have hxX : x ∈ X i := mem_filter.mpr ⟨hxD', rfl⟩
      have hxY : x ∉ Y i := fun h => hxBad (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
      rcases mem_union.mp (hcov i x (mem_sdiff.mpr ⟨hxX, hxY⟩) y hy hxy) with he | he
      · exact mem_union_left _ he
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, he⟩)
    · exact mem_union_left _ (hout x hxD' y hy hxy)

end EG
