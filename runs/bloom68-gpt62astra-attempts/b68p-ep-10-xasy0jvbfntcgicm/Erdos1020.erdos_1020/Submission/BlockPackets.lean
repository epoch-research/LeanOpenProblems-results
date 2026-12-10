import Submission.BlockDefs

/-! # Saturation of adjacent layers at the perfect-packing boundary

Maximize the link and the core subject to `Layers`. Adjoining the first missing
link and all its extensions must then create a forbidden configuration. Exchanging
one of its edges if necessary gives a packing in the *old* core.
-/

namespace Erdos1020.Blocks
open Finset Shift

private lemma apart_insert {m : ℕ} {M : Family m} {a : Finset (Fin m)}
    (hd : (M : Set (Finset (Fin m))).PairwiseDisjoint id)
    (ha : ∀ b ∈ M, Disjoint a b) :
    ((insert a M : Family m) : Set (Finset (Fin m))).PairwiseDisjoint id := by
  rw [coe_insert]
  exact hd.insert (fun b hb _ => ha b hb)

/-- Splitting at the last vertex gives compatible layers before enlargement. -/
theorem layers_of_shifted {m r s : ℕ} (D : Family (m+1)) (hd : IsShifted D)
    (hu : Uniform D r) (hb : NoMatching D (s+1)) : Layers r s (lastLink D) (deletion D) := by
  have last_avoid (b : Finset (Fin m)) : Fin.last m ∉ b.map Fin.castSuccEmb := by
    simp [Fin.castSuccEmb_apply]
  refine ⟨uniform_lastLink hu, uniform_deletion hu, isShifted_lastLink hd, isShifted_deletion hd,
    ?_, ?_⟩
  · intro a ha e hsub hc
    have hsize : a.card + 1 = r := by
      simpa only [card_insert_of_notMem (last_avoid a), card_map] using hu _ (mem_lastLink.mp ha)
    obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, hsize.trans hc.symm⟩
    rw [mem_deletion, map_insert]
    exact complete_lastLink hd ha (fun h => hx ((mem_map' Fin.castSuccEmb).mp h))
  · intro a ha M hM hc hdM hav
    let N := M.image (map Fin.castSuccEmb)
    let e := insert (Fin.last m) (a.map Fin.castSuccEmb)
    have hse : e ∉ N := by
      intro h
      obtain ⟨b, _, he⟩ := mem_image.mp h
      exact last_avoid b (he ▸ mem_insert_self ..)
    apply hb
    refine ⟨insert e N, insert_subset (mem_lastLink.mp ha) ?_, ?_, apart_insert ?_ ?_⟩
    · intro b h
      obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      exact mem_deletion.mp (hM ht)
    · rw [card_insert_of_notMem hse, card_image_of_injective _ (map_injective Fin.castSuccEmb), hc]
    · intro b hb c hc hbc
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
      exact (disjoint_map _).mpr (hdM ht hu (fun heq => hbc (congrArg _ heq)))
    · intro b hb
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      exact disjoint_insert_left.mpr ⟨last_avoid t, (disjoint_map _).mpr (hav t ht)⟩

/-- Maximize total size among extensions of the two given layers. -/
private lemma maximal_layers {m r s : ℕ} {L₀ C₀ : Family m} (h₀ : Layers r s L₀ C₀) :
    ∃ L C : Family m, L₀ ⊆ L ∧ C₀ ⊆ C ∧ Layers r s L C ∧
      ∀ L' C' : Family m, L ⊆ L' → C ⊆ C' → Layers r s L' C' →
        L'.card + C'.card ≤ L.card + C.card := by
  let S : Set (Family m × Family m) := {p | L₀ ⊆ p.1 ∧ C₀ ⊆ p.2 ∧ Layers r s p.1 p.2}
  obtain ⟨⟨L, C⟩, ⟨hL, hC, hl⟩, hmax⟩ := S.exists_max_image
    (fun p => p.1.card + p.2.card) S.toFinite ⟨(L₀, C₀), Subset.rfl, Subset.rfl, h₀⟩
  exact ⟨L, C, hL, hC, hl, fun L' C' hL' hC' hl' =>
    hmax (L', C') ⟨hL.trans hL', hC.trans hC', hl'⟩⟩

/-- Pack `k` disjoint `r`-sets in any set with room for them. -/
private lemma pack_edges {m r : ℕ} (hr : 0 < r) (k : ℕ) (U : Finset (Fin m)) (hU : r*k ≤ U.card) :
    ∃ M : Family m, M.card = k ∧ (M : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      ∀ b ∈ M, b ⊆ U ∧ b.card = r := by
  induction k generalizing U with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hU
    obtain ⟨t, htU, ht⟩ := exists_subset_card_eq (by omega : r ≤ U.card)
    obtain ⟨M, hM, hdM, hs⟩ := ih (U \ t) (by rw [card_sdiff_of_subset htU, ht]; omega)
    have hd (b) (hb : b ∈ M) : Disjoint t b := disjoint_of_subset_right (hs b hb).1 disjoint_sdiff
    have hnew : t ∉ M := fun h => (card_pos.mp (ht.symm ▸ hr)).ne_empty
      ((disjoint_self_iff_empty _).mp (hd t h))
    refine ⟨insert t M, by rw [card_insert_of_notMem hnew, hM], apart_insert hdM hd, ?_⟩
    intro b hb
    obtain rfl | hb := mem_insert.mp hb
    · exact ⟨htU, ht⟩
    · exact ⟨(hs b hb).1.trans sdiff_subset, (hs b hb).2⟩

/-- A full link would force every `r`-set into the core, including a forbidden packing. -/
private lemma missing_link {m r s : ℕ} (hr : 0 < r) (hm : r-1 ≤ m) (hroom : r*s ≤ m-(r-1))
    {L C : Family m} (hl : Layers r s L C) :
    ∃ W : Finset (Fin m), W.card = r-1 ∧ W ∉ L := by
  by_contra! full
  obtain ⟨a, _, ha⟩ := exists_subset_card_eq (by simpa using hm : r-1 ≤ (univ : Finset (Fin m)).card)
  obtain ⟨M, hM, hdM, hs⟩ := pack_edges hr s aᶜ
    (by simpa only [card_compl, Fintype.card_fin, ha] using hroom)
  refine hl.block a (full a ha) M ?_ hM hdM (fun b hb => subset_compl_iff_disjoint_left.mp (hs b hb).1)
  intro b hb
  obtain ⟨t, htb, ht⟩ := exists_subset_card_eq (show r-1 ≤ b.card by rw [(hs b hb).2]; exact Nat.sub_le ..)
  exact hl.extend t (full t ht) b htb (hs b hb).2

/-- On reversing the vertices, the smallest differing vertex becomes the largest.
Thus the first missing `k`-set maximizes colex on its reversed image. -/
private lemma first_missing {m k : ℕ} {L : Family m}
    (h : ∃ W : Finset (Fin m), W.card = k ∧ W ∉ L) :
    ∃ W : Finset (Fin m), W.card = k ∧ W ∉ L ∧ ∀ a, Earlier a W → a ∈ L := by
  let rev : Fin m ↪ Fin m := Fin.revPerm.toEmbedding
  let key (e : Finset (Fin m)) := toColex (e.map rev)
  let S : Set (Finset (Fin m)) := {e | e.card = k ∧ e ∉ L}
  obtain ⟨W, ⟨hW, hmiss⟩, hmax⟩ := S.exists_max_image key S.toFinite h
  refine ⟨W, hW, hmiss, ?_⟩
  rintro a ⟨hc, x, hxa, hxW, hxy⟩
  by_contra ha
  apply (hmax a ⟨hc.trans hW, ha⟩).not_gt
  apply Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
  refine ⟨rev x, (mem_map' rev).mpr hxa, fun h => hxW ((mem_map' rev).mp h), ?_⟩
  intro z hzW hza
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hzW
  exact Fin.rev_lt_rev.mpr (hxy y hy (fun h => hza ((mem_map' rev).mpr h)))

/-- Under a left shift the only vertex lost is `j`, and the new `i` precedes it. -/
private lemma earlier_shift {m : ℕ} {W : Finset (Fin m)} {i j : Fin m}
    (hij : i < j) (hj : j ∈ W) (hi : i ∉ W) : Earlier (insert i (W.erase j)) W := by
  refine ⟨?_, i, mem_insert_self .., hi, ?_⟩
  · rw [card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)), card_erase_add_one hj]
  · intro y hy hy'
    obtain rfl | hne := eq_or_ne y j
    · exact hij
    · exact (hy' (mem_insert_of_mem (mem_erase.mpr ⟨hne, hy⟩))).elim

private def addCone {m : ℕ} (r : ℕ) (C : Family m) (W : Finset (Fin m)) : Family m :=
  C ∪ (Trace.layer m r).filter (W ⊆ ·)

private lemma mem_addCone {m r : ℕ} {C : Family m} {W e : Finset (Fin m)} :
    e ∈ addCone r C W ↔ e ∈ C ∨ e.card = r ∧ W ⊆ e := by simp [addCone]

/-- In the enlargement every condition except `block` holds: shifting out of `W`
leaves an extension of an earlier member of the old link. -/
private lemma configuration_of_enlargement {m r s : ℕ} {L C : Family m} {W : Finset (Fin m)}
    (hl : Layers r s L C) (hW : W.card = r-1) (hearly : ∀ a, Earlier a W → a ∈ L)
    (hbad : ¬ Layers r s (insert W L) (addCone r C W)) :
    ∃ a ∈ insert W L, ∃ M : Family m, M ⊆ addCone r C W ∧ M.card = s ∧
      (M : Set (Finset (Fin m))).PairwiseDisjoint id ∧ ∀ b ∈ M, Disjoint a b := by
  by_contra h
  apply hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha M hM hc hd hav => h ⟨a, ha, M, hM, hc, hd, hav⟩⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hW
    · exact hl.linkSize _ ha
  · intro e he
    exact (mem_addCone.mp he).elim (hl.coreSize e) And.left
  · intro a ha i j hij hj hi
    apply mem_insert_of_mem
    rcases mem_insert.mp ha with rfl | ha
    · exact hearly _ (earlier_shift hij hj hi)
    · exact hl.shiftL ha hij hj hi
  · intro e he i j hij hj hi
    apply mem_addCone.mpr
    rcases mem_addCone.mp he with he | ⟨hc, hWe⟩
    · exact Or.inl (hl.shiftC he hij hj hi)
    have hsize : (insert i (e.erase j)).card = r := by
      rw [card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)), card_erase_add_one hj, hc]
    by_cases hjW : j ∈ W
    · have ha := hearly _ (earlier_shift hij hjW (fun h => hi (hWe h)))
      exact Or.inl (hl.extend _ ha _ (insert_subset_insert i (erase_subset_erase j hWe)) hsize)
    · exact Or.inr ⟨hsize, fun x hx => mem_insert_of_mem
        (mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hjW, hWe hx⟩)⟩
  · intro a ha e hsub hc
    apply mem_addCone.mpr
    rcases mem_insert.mp ha with rfl | ha
    · exact Or.inr ⟨hc, hsub⟩
    · exact Or.inl (hl.extend _ ha _ hsub hc)

/-- If `a` is old, the forbidden configuration needs a new core edge `insert x W`.
Exchange that edge for `insert x a`; all other edges already avoid `W`. -/
private lemma extract_old_packets {m r s : ℕ} (hr : 2 ≤ r) {L C : Family m} {W a : Finset (Fin m)}
    (hl : Layers r s L C) (hW : W.card = r-1) (ha : a ∈ insert W L) {M : Family m}
    (hM : M ⊆ addCone r C W) (hc : M.card = s) (hd : (M : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hav : ∀ b ∈ M, Disjoint a b) :
    ∃ B : Family m, B ⊆ C ∧ B.card = s ∧ (B : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      ∀ b ∈ B, Disjoint W b := by
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < W.card)
  have old (b) (hb : b ∈ M) (hdW : Disjoint W b) : b ∈ C := by
    rcases mem_addCone.mp (hM hb) with h | ⟨_, hWb⟩
    · exact h
    · exact (disjoint_left.mp hdW hw (hWb hw)).elim
  rcases mem_insert.mp ha with rfl | ha
  · exact ⟨M, fun b hb => old b hb (hav b hb), hc, hd, hav⟩
  have hnot : ¬ M ⊆ C := fun h => hl.block a ha M h hc hd hav
  obtain ⟨t, ht, hnew⟩ := Finset.not_subset.mp hnot
  obtain ⟨hct, hWt⟩ := (mem_addCone.mp (hM ht)).resolve_left hnew
  obtain ⟨x, hx, heq⟩ := exists_eq_insert_iff.mpr ⟨hWt, by omega⟩
  have hxt : x ∈ t := heq ▸ mem_insert_self ..
  have hxa : x ∉ a := disjoint_right.mp (hav t ht) hxt
  have heC : insert x a ∈ C := hl.extend a ha _ (subset_insert x a)
    (by rw [card_insert_of_notMem hxa, hl.linkSize a ha]; omega)
  let R := M.erase t
  have hR (b) (hb : b ∈ R) : Disjoint t b :=
    hd ht (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm
  have avoidR (b) (hb : b ∈ R) : Disjoint W b := (hR b hb).mono_left hWt
  have fresh : insert x a ∉ R := fun h => disjoint_left.mp (hR _ h) hxt (mem_insert_self ..)
  refine ⟨insert (insert x a) R, insert_subset heC (fun b hb => old b (mem_of_mem_erase hb) (avoidR b hb)),
    by rw [card_insert_of_notMem fresh, card_erase_add_one ht, hc],
    apart_insert (hd.subset (coe_subset.mpr (erase_subset t M))) ?_, ?_⟩
  · intro b hb
    exact disjoint_insert_left.mpr ⟨disjoint_left.mp (hR b hb) hxt, hav b (mem_of_mem_erase hb)⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact disjoint_insert_right.mpr ⟨hx, (hav t ht).symm.mono_left hWt⟩
    · exact avoidR b hb

/-- The saturated layers contain the original link and deletion, and the complement
of their first missing link is partitioned into `s` core packets. -/
theorem exists_packets {m r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hm : m = r*s+(r-1))
    (D : Family (m+1)) (hd : IsShifted D) (hu : Uniform D r) (hb : NoMatching D (s+1)) :
    ∃ L C B : Family m, ∃ W : Finset (Fin m), lastLink D ⊆ L ∧ deletion D ⊆ C ∧
      Layers r s L C ∧ Packets r s L C B W := by
  obtain ⟨L, C, hL, hC, hl, hmax⟩ := maximal_layers (layers_of_shifted D hd hu hb)
  have hfit : r-1 ≤ m := (Nat.sub_le r 1).trans ((Nat.le_mul_of_pos_right r hs).trans (by omega))
  obtain ⟨W, hW, hmiss, hearly⟩ := first_missing (missing_link (by omega) hfit (by omega) hl)
  have hsub : C ⊆ addCone r C W := subset_union_left
  have hbad : ¬ Layers r s (insert W L) (addCone r C W) := by
    intro h
    have hle := hmax _ _ (subset_insert W L) hsub h
    rw [card_insert_of_notMem hmiss] at hle
    have := card_le_card hsub
    omega
  obtain ⟨a, ha, M, hM, hcM, hdM, havM⟩ := configuration_of_enlargement hl hW hearly hbad
  obtain ⟨B, hB, hc, hdB, hav⟩ := extract_old_packets hr hl hW ha hM hcM hdM havM
  refine ⟨L, C, B, W, hL, hC, hl, hW, hmiss, hearly, hB, hc, hdB, hav, ?_⟩
  apply eq_univ_of_card
  have hnum : (∑ b ∈ B, (id b).card) = B.card * r := sum_const_nat (fun b h => hl.coreSize b (hB h))
  rw [card_union_of_disjoint ((disjoint_biUnion_right W B id).mpr hav), card_biUnion hdB, hnum,
    hW, hc, Fintype.card_fin, Nat.mul_comm s r, Nat.add_comm, hm]

end Erdos1020.Blocks
