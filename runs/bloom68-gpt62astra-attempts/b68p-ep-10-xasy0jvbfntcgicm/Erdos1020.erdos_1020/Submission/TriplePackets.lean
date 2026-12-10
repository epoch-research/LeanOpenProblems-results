import Submission.TripleDefs

/-! Saturating the link and core of a shifted triple system yields a missing
pair whose complement is partitioned into core triples. -/
namespace Erdos1020.Triples

open Finset Shift

private lemma apart_insert {m : ℕ} {M : Family m} {a : Finset (Fin m)}
    (hd : (M : Set (Finset (Fin m))).PairwiseDisjoint id)
    (ha : ∀ b ∈ M, Disjoint a b) :
    ((insert a M : Family m) : Set (Finset (Fin m))).PairwiseDisjoint id := by
  rw [coe_insert]
  exact hd.insert (fun b hb _ => ha b hb)

/-- Splitting at the last vertex gives compatible layers before any enlargement. -/
theorem layers_of_shifted {m s : ℕ} (D : Family (m+1)) (hd : IsShifted D)
    (hu : Uniform D 3) (hb : NoMatching D (s+1)) : Layers (lastLink D) (deletion D) s := by
  have hp : Uniform (lastLink D) 2 := uniform_lastLink hu
  refine ⟨hp, uniform_deletion hu, isShifted_lastLink hd, isShifted_deletion hd, ?_, ?_⟩
  · intro a ha e hsub hc
    obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by rw [hp a ha, hc]⟩
    rw [mem_deletion, map_insert]
    exact complete_lastLink hd ha (fun h => hx ((mem_map' Fin.castSuccEmb).mp h))
  · intro a ha M hM hc hdM hav
    let N := M.image (map Fin.castSuccEmb)
    let e := insert (Fin.last m) (a.map Fin.castSuccEmb)
    have last_avoid (b : Finset (Fin m)) : Fin.last m ∉ b.map Fin.castSuccEmb := by
      simp [Fin.castSuccEmb_apply]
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

/-- Maximize the total size, retaining both starting layers. -/
private lemma maximal_layers {m s : ℕ} {L₀ C₀ : Family m} (h₀ : Layers L₀ C₀ s) :
    ∃ L C : Family m, L₀ ⊆ L ∧ C₀ ⊆ C ∧ Layers L C s ∧
      ∀ L' C' : Family m, L ⊆ L' → C ⊆ C' → Layers L' C' s →
        L'.card + C'.card ≤ L.card + C.card := by
  let S : Set (Family m × Family m) := {p | L₀ ⊆ p.1 ∧ C₀ ⊆ p.2 ∧ Layers p.1 p.2 s}
  obtain ⟨⟨L, C⟩, ⟨hL, hC, hl⟩, hmax⟩ := S.exists_max_image
    (fun p => p.1.card + p.2.card) S.toFinite ⟨(L₀, C₀), Subset.rfl, Subset.rfl, h₀⟩
  exact ⟨L, C, hL, hC, hl, fun L' C' hL' hC' hl' =>
    hmax (L', C') ⟨hL.trans hL', hC.trans hC', hl'⟩⟩

/-- Pack `k` disjoint triples inside a set with room for them. -/
private lemma pack_triples {m : ℕ} (k : ℕ) (U : Finset (Fin m)) (hU : 3*k ≤ U.card) :
    ∃ M : Family m, M.card = k ∧ (M : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      ∀ b ∈ M, b ⊆ U ∧ b.card = 3 := by
  induction k generalizing U with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨t, htU, ht⟩ := exists_subset_card_eq (by omega : 3 ≤ U.card)
    obtain ⟨M, hM, hdM, hs⟩ := ih (U \ t) (by rw [card_sdiff_of_subset htU, ht]; omega)
    have hd (b) (hb : b ∈ M) : Disjoint t b := disjoint_of_subset_right (hs b hb).1 disjoint_sdiff
    have hnew : t ∉ M := fun h => (card_pos.mp (by omega : 0 < t.card)).ne_empty
      ((disjoint_self_iff_empty _).mp (hd t h))
    refine ⟨insert t M, by rw [card_insert_of_notMem hnew, hM], apart_insert hdM hd, ?_⟩
    intro b hb
    obtain rfl | hb := mem_insert.mp hb
    · exact ⟨htU, ht⟩
    · exact ⟨(hs b hb).1.trans sdiff_subset, (hs b hb).2⟩

/-- If every pair were present, its complement would contain a forbidden packing. -/
private lemma missing_pair {m s : ℕ} (hm : 2 ≤ m) (hroom : 3*s ≤ m-2)
    {L C : Family m} (hl : Layers L C s) :
    ∃ W : Finset (Fin m), W.card = 2 ∧ W ∉ L := by
  by_contra! full
  obtain ⟨a, _, ha⟩ := exists_subset_card_eq (by simpa using hm : 2 ≤ (univ : Finset (Fin m)).card)
  obtain ⟨M, hM, hdM, hs⟩ := pack_triples s aᶜ (by simpa only [card_compl, Fintype.card_fin, ha] using hroom)
  refine hl.block a (full a ha) M ?_ hM hdM (fun b hb => subset_compl_iff_disjoint_left.mp (hs b hb).1)
  intro b hb
  obtain ⟨t, htb, ht⟩ := exists_subset_card_eq (show 2 ≤ b.card by rw [(hs b hb).2]; decide)
  exact hl.extend t (full t ht) b htb (hs b hb).2

private lemma sorted_pair {m : ℕ} {W : Finset (Fin m)} (hc : W.card = 2) :
    ∃ u v : Fin m, u < v ∧ W = {u, v} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨u, v, h, rfl⟩
  · exact ⟨v, u, h, pair_comm ..⟩

private lemma first_missing_pair {m : ℕ} {L : Family m}
    (h : ∃ W : Finset (Fin m), W.card = 2 ∧ W ∉ L) :
    ∃ W : Finset (Fin m), W.card = 2 ∧ W ∉ L ∧ ∀ a, Earlier a W → a ∈ L := by
  let S : Set (Fin m × Fin m) := {p | p.1 < p.2 ∧ {p.1, p.2} ∉ L}
  obtain ⟨W, hc, hW⟩ := h
  obtain ⟨u, v, huv, rfl⟩ := sorted_pair hc
  obtain ⟨⟨x, y⟩, ⟨hxy, hmiss⟩, hmin⟩ := S.exists_min_image toLex S.toFinite ⟨(u,v), huv, hW⟩
  refine ⟨{x,y}, card_pair hxy.ne, hmiss, ?_⟩
  rintro a ⟨i, j, x', y', hij, hxy', rfl, heq, hlt⟩
  by_contra ha
  have heq' : ({x,y} : Set (Fin m)) = {x',y'} := by
    simpa only [coe_insert, coe_singleton] using congrArg (fun p : Finset (Fin m) => (p : Set (Fin m))) heq
  rcases Set.pair_eq_pair_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Prod.Lex.toLex_lt_toLex.mpr hlt).not_ge (hmin (i,j) ⟨hij, ha⟩)
  · exact hxy.asymm hxy'

/-- Lowering either element of a pair produces a lexicographically earlier pair,
even if the new vertex changes the order of its two entries. -/
private lemma earlier_shift {m : ℕ} {W : Finset (Fin m)} (hW : W.card = 2)
    {i j : Fin m} (hij : i < j) (hj : j ∈ W) (hi : i ∉ W) :
    Earlier (insert i (W.erase j)) W := by
  obtain ⟨u, v, huv, rfl⟩ := sorted_pair hW
  obtain rfl | hj := mem_insert.mp hj
  · rw [erase_insert (by simpa only [mem_singleton] using huv.ne)]
    exact ⟨i, v, j, v, hij.trans huv, huv, rfl, rfl, Or.inl hij⟩
  · obtain rfl := mem_singleton.mp hj
    rw [erase_insert_of_ne huv.ne, erase_singleton, insert_empty]
    have hiu : i ≠ u := fun h => hi (h ▸ mem_insert_self ..)
    rcases lt_or_gt_of_ne hiu with h | h
    · exact ⟨i, u, u, j, h, huv, rfl, rfl, Or.inl h⟩
    · exact ⟨u, i, u, j, h, huv, pair_comm .., rfl, Or.inr ⟨rfl, hij⟩⟩

/-- Adjoin all triples containing `W` to the core. -/
private def addCone {m : ℕ} (C : Family m) (W : Finset (Fin m)) : Family m :=
  C ∪ (Trace.layer m 3).filter (W ⊆ ·)

private lemma mem_addCone {m : ℕ} {C : Family m} {W e : Finset (Fin m)} :
    e ∈ addCone C W ↔ e ∈ C ∨ e.card = 3 ∧ W ⊆ e := by simp [addCone]

/-- In the enlarged layers every condition except `block` holds: when a shift
moves a vertex out of `W`, the result contains an earlier pair of the old link. -/
private lemma configuration_of_enlargement {m s : ℕ} {L C : Family m} {W : Finset (Fin m)}
    (hl : Layers L C s) (hW : W.card = 2) (hearly : ∀ a, Earlier a W → a ∈ L)
    (hbad : ¬ Layers (insert W L) (addCone C W) s) :
    ∃ a ∈ insert W L, ∃ M : Family m, M ⊆ addCone C W ∧ M.card = s ∧
      (M : Set (Finset (Fin m))).PairwiseDisjoint id ∧ ∀ b ∈ M, Disjoint a b := by
  by_contra h
  apply hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a ha M hM hc hd hav => h ⟨a, ha, M, hM, hc, hd, hav⟩⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hW
    · exact hl.pairs _ ha
  · intro e he
    exact (mem_addCone.mp he).elim (hl.triples e) And.left
  · intro a ha i j hij hj hi
    apply mem_insert_of_mem
    rcases mem_insert.mp ha with rfl | ha
    · exact hearly _ (earlier_shift hW hij hj hi)
    · exact hl.shiftL ha hij hj hi
  · intro e he i j hij hj hi
    apply mem_addCone.mpr
    rcases mem_addCone.mp he with he | ⟨hc, hWe⟩
    · exact Or.inl (hl.shiftC he hij hj hi)
    have hsize : (insert i (e.erase j)).card = 3 := by
      rw [card_insert_of_notMem (fun h => hi (mem_of_mem_erase h)), card_erase_add_one hj, hc]
    by_cases hjW : j ∈ W
    · have ha := hearly _ (earlier_shift hW hij hjW (fun h => hi (hWe h)))
      exact Or.inl (hl.extend _ ha _ (insert_subset_insert i (erase_subset_erase j hWe)) hsize)
    · exact Or.inr ⟨hsize, fun x hx => mem_insert_of_mem
        (mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hjW, hWe hx⟩)⟩
  · intro a ha e hsub hc
    apply mem_addCone.mpr
    rcases mem_insert.mp ha with rfl | ha
    · exact Or.inr ⟨hc, hsub⟩
    · exact Or.inl (hl.extend _ ha _ hsub hc)

/-- If the configuration's pair is old, a new triple `W ∪ {x}` is used.
Replace this triple by `a ∪ {x}`; every other triple already avoids `W`. -/
private lemma extract_old_triples {m s : ℕ} {L C : Family m} {W a : Finset (Fin m)}
    (hl : Layers L C s) (hW : W.card = 2) (ha : a ∈ insert W L) {M : Family m}
    (hM : M ⊆ addCone C W) (hc : M.card = s) (hd : (M : Set (Finset (Fin m))).PairwiseDisjoint id)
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
  obtain ⟨x, hx, heq⟩ := exists_eq_insert_iff.mpr ⟨hWt, by rw [hW, hct]⟩
  have hxt : x ∈ t := heq ▸ mem_insert_self ..
  have hxa : x ∉ a := disjoint_right.mp (hav t ht) hxt
  have heC : insert x a ∈ C := hl.extend a ha _ (subset_insert x a)
    (by rw [card_insert_of_notMem hxa, hl.pairs a ha])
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

/-- Saturate the initial layers, then add the lex-first missing pair. The
resulting violation of `block` gives packets in the layers *before* this last addition. -/
theorem exists_packets {m s : ℕ} (hm : m = 3*s+2) (hs : 2 ≤ s) (D : Family (m+1))
    (hd : IsShifted D) (hu : Uniform D 3) (hb : NoMatching D (s+1)) :
    ∃ L C B : Family m, ∃ W : Finset (Fin m), lastLink D ⊆ L ∧ deletion D ⊆ C ∧
      Layers L C s ∧ Packets L C B W s := by
  obtain ⟨L, C, hL, hC, hl, hmax⟩ := maximal_layers (layers_of_shifted D hd hu hb)
  have hm₂ : 2 ≤ m := hs.trans (by omega)
  obtain ⟨W, hW, hmiss, hearly⟩ := first_missing_pair (missing_pair hm₂ (by omega) hl)
  have hsub : C ⊆ addCone C W := subset_union_left
  have hbad : ¬ Layers (insert W L) (addCone C W) s := by
    intro h
    have hle := hmax _ _ (subset_insert W L) hsub h
    rw [card_insert_of_notMem hmiss] at hle
    have := card_le_card hsub
    omega
  obtain ⟨a, ha, M, hM, hcM, hdM, havM⟩ := configuration_of_enlargement hl hW hearly hbad
  obtain ⟨B, hB, hc, hdB, hav⟩ := extract_old_triples hl hW ha hM hcM hdM havM
  refine ⟨L, C, B, W, hL, hC, hl, hW, hmiss, hearly, hB, hc, hdB, hav, ?_⟩
  apply eq_univ_of_card
  have hnum : (∑ b ∈ B, (id b).card) = B.card * 3 := sum_const_nat (fun b h => hl.triples b (hB h))
  rw [card_union_of_disjoint ((disjoint_biUnion_right W B id).mpr hav), card_biUnion hdB, hnum,
    hW, hc, Fintype.card_fin]
  omega

end Erdos1020.Triples
