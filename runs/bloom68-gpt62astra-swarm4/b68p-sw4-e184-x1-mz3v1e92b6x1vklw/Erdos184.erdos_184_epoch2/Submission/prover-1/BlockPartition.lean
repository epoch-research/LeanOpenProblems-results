import Submission.BlockSpec

/-!
# A partition into cut-dense blocks

We charge a block `D` its squared size plus `L^50` times the number of directed edges
leaving it. On splitting `D`, only the two directions of the splitting cut are newly
charged. If the cut violates `CutDense`, the decrease in squared sizes pays for both.
-/

namespace Erdos184.Blocks

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

private noncomputable abbrev edgeCount (S T : Finset V) : ℕ := (G.interedges S T).card

private lemma edgeCount_comm (S T : Finset V) : edgeCount G S T = edgeCount G T S := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) S T

private lemma edgeCount_union_right (A : Finset V) {S T : Finset V} (h : Disjoint S T) :
    edgeCount G A (S ∪ T) = edgeCount G A S + edgeCount G A T := by
  have he : G.interedges A (S ∪ T) = G.interedges A S ∪ G.interedges A T := by
    ext e
    simp only [G.mem_interedges_iff, mem_union]
    tauto
  exact (congrArg card he).trans (card_union_of_disjoint (G.interedges_disjoint_right A h))

private lemma edgeCount_union_left {S T : Finset V} (h : Disjoint S T) (A : Finset V) :
    edgeCount G (S ∪ T) A = edgeCount G S A + edgeCount G T A := by
  rw [edgeCount_comm G (S ∪ T), edgeCount_union_right G A h,
    edgeCount_comm G A S, edgeCount_comm G A T]

variable [Fintype V]

/-- The square term counts as-yet unseparated ordered pairs. -/
private noncomputable def blockCost (q : ℕ) (D : Finset V) : ℕ :=
  D.card ^ 2 + q * edgeCount G D (univ \ D)

private lemma blockCost_split_le (q : ℕ) {D S : Finset V} (hS : S ⊆ D)
    (hcut : q * edgeCount G S (D \ S) ≤ S.card * (D \ S).card) :
    blockCost G q S + blockCost G q (D \ S) ≤ blockCost G q D := by
  let T := D \ S
  let O := univ \ D
  have hST : Disjoint S T := disjoint_sdiff
  have hOD : Disjoint O D := disjoint_sdiff.symm
  have hU : S ∪ T = D := union_sdiff_of_subset hS
  have hOS : O ∪ T = univ \ S := sdiff_union_sdiff_cancel (subset_univ D) hS
  have hOT : univ \ T = O ∪ S := sdiff_sdiff_eq_sdiff_union (subset_univ S)
  have eS : edgeCount G S (univ \ S) = edgeCount G S O + edgeCount G S T := by
    rw [← hOS, edgeCount_union_right G S (hOD.mono_right sdiff_subset)]
  have eT : edgeCount G T (univ \ T) = edgeCount G T O + edgeCount G S T := by
    rw [hOT, edgeCount_union_right G T (hOD.mono_right hS), edgeCount_comm G T S]
  have eD : edgeCount G D O = edgeCount G S O + edgeCount G T O := by
    rw [← hU]; exact edgeCount_union_left G hST O
  have cD : D.card = S.card + T.card := by rw [← hU, card_union_of_disjoint hST]
  change (S.card ^ 2 + q * edgeCount G S (univ \ S)) +
    (T.card ^ 2 + q * edgeCount G T (univ \ T)) ≤ D.card ^ 2 + q * edgeCount G D O
  change q * edgeCount G S T ≤ S.card * T.card at hcut
  rw [eS, eT, eD, cD]
  nlinarith only [hcut]

private lemma exists_partition_cost_le (L : ℕ) (D : Finset V) :
    ∃ P : Finpartition D, (∀ A ∈ P.parts, CutDense G L A) ∧
      ∑ A ∈ P.parts, blockCost G (L ^ 50) A ≤ blockCost G (L ^ 50) D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : CutDense G L D
    · refine ⟨⊤, ?_, ?_⟩
      · intro A hA
        rwa [mem_singleton.mp (Finpartition.parts_top_subset D hA)]
      · simpa using sum_le_sum_of_subset (f := blockCost G (L ^ 50))
          (Finpartition.parts_top_subset D)
    · unfold CutDense at hd
      push Not at hd
      obtain ⟨S, hS, hcut⟩ := hd
      have hlt : S ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨hS, by rintro rfl; simp at hcut⟩
      have hne : S.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hcut)
      obtain ⟨P, hp, cp⟩ := ih S hlt
      obtain ⟨Q, hq, cq⟩ := ih (D \ S) (sdiff_ssubset hS hne)
      have hST : Disjoint S (D \ S) := disjoint_sdiff
      let R : Finpartition D := {
        parts := P.parts ∪ Q.parts
        supIndep := P.supIndep.union Q.supIndep (by rwa [P.sup_parts, Q.sup_parts])
        sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts, sup_eq_union, union_sdiff_of_subset hS]
        bot_notMem := fun h ↦ (mem_union.mp h).elim P.bot_notMem Q.bot_notMem }
      refine ⟨R, fun A hA ↦ (mem_union.mp hA).elim (hp A) (hq A), ?_⟩
      have hpq : Disjoint P.parts Q.parts := disjoint_left.mpr fun A ha hb ↦
        P.ne_bot ha (disjoint_self.mp (hST.mono (P.le ha) (Q.le hb)))
      change ∑ A ∈ P.parts ∪ Q.parts, _ ≤ _
      rw [sum_union hpq]
      exact (add_le_add cp cq).trans (blockCost_split_le G _ hS hcut.le)

/-- A full cut-dense partition, with an ordered-pair budget for edges between parts. -/
theorem exists_cutDense_finpartition (L : ℕ) :
    ∃ P : Finpartition (univ : Finset V), (∀ D ∈ P.parts, CutDense G L D) ∧
      (∑ D ∈ P.parts, D.card ^ 2) + L ^ 50 *
        (∑ D ∈ P.parts, (G.interedges D (univ \ D)).card) ≤ (Fintype.card V) ^ 2 := by
  obtain ⟨P, hd, hc⟩ := exists_partition_cost_le G L univ
  refine ⟨P, hd, ?_⟩
  simpa only [blockCost, edgeCount, sum_add_distrib, ← mul_sum, card_univ, sdiff_self, bot_eq_empty,
    interedges_def, product_empty, filter_empty, card_empty, mul_zero, add_zero] using hc

private lemma edgeCount_univ (D : Finset V) :
    edgeCount G D univ = ∑ v ∈ D, G.degree v := by
  change (Rel.interedges G.Adj D univ).card = _
  rw [Rel.interedges_eq_biUnion, card_biUnion]
  · simp only [card_map, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  · intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro e hu hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hu
    obtain ⟨y, _, he⟩ := mem_map.mp hv
    exact huv (congrArg Prod.fst he).symm

/-- All the degree not accounted for by the internal edges must leave the block. -/
private lemma small_block_outgoing (k d : ℕ) (hdeg : ∀ v, k + d ≤ G.degree v)
    (D : Finset V) (hD : D.card ≤ k) : D.card * d ≤ edgeCount G D (univ \ D) := by
  have h : D.card * (k + d) ≤ edgeCount G D univ := calc
    D.card * (k + d) = ∑ _v ∈ D, (k + d) := by simp
    _ ≤ ∑ v ∈ D, G.degree v := sum_le_sum fun v _ ↦ hdeg v
    _ = _ := (edgeCount_univ G D).symm
  have hsplit := edgeCount_union_right G D (disjoint_sdiff (s := D) (t := univ))
  rw [union_sdiff_of_subset (subset_univ D)] at hsplit
  rw [hsplit, Nat.mul_add] at h
  have hin : edgeCount G D D ≤ D.card * k :=
    (G.card_interedges_le_mul D D).trans (Nat.mul_le_mul_left _ hD)
  omega

/-- Keep only the parts of size at least `k`. If degrees are at least `k + d`, each
omitted vertex accounts for at least `d` directed edges leaving its original part. -/
theorem exists_large_cutDense_parts (L k d : ℕ) (hdeg : ∀ v, k + d ≤ G.degree v) :
    ∃ parts : Finset (Finset V), (parts : Set (Finset V)).PairwiseDisjoint id ∧
      parts.card * k ≤ Fintype.card V ∧
      (univ \ parts.biUnion id).card * (d * L ^ 50) ≤ (Fintype.card V) ^ 2 ∧
      ∀ D ∈ parts, k ≤ D.card ∧ CutDense G L D := by
  obtain ⟨P, hd, hc⟩ := exists_cutDense_finpartition G L
  let big := P.parts.filter fun D ↦ k ≤ D.card
  let small := P.parts.filter fun D ↦ D.card < k
  have hbig : big ⊆ P.parts := filter_subset _ _
  have hsmall : small ⊆ P.parts := filter_subset _ _
  refine ⟨big, P.disjoint.subset (coe_subset.mpr hbig), ?_, ?_,
    fun D hD ↦ ⟨(mem_filter.mp hD).2, hd D (hbig hD)⟩⟩
  · calc
      big.card * k = ∑ _D ∈ big, k := by simp
      _ ≤ ∑ D ∈ big, D.card := sum_le_sum fun _ hD ↦ (mem_filter.mp hD).2
      _ ≤ ∑ D ∈ P.parts, D.card := sum_le_sum_of_subset hbig
      _ = _ := by simpa only [card_univ] using P.sum_card_parts
  · have hcover : univ \ big.biUnion id ⊆ small.biUnion id := by
      intro v hv
      obtain ⟨D, hD, hvD⟩ := P.exists_mem (mem_univ v)
      by_cases h : k ≤ D.card
      · exact ((mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hD, h⟩, hvD⟩)).elim
      · exact mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hD, lt_of_not_ge h⟩, hvD⟩
    have hmiss : (univ \ big.biUnion id).card ≤ ∑ D ∈ small, D.card :=
      (card_le_card hcover).trans (card_biUnion_le (s := small) (t := id))
    have hout : (univ \ big.biUnion id).card * d ≤
        ∑ D ∈ P.parts, edgeCount G D (univ \ D) := calc
      _ ≤ (∑ D ∈ small, D.card) * d := Nat.mul_le_mul_right d hmiss
      _ = ∑ D ∈ small, D.card * d := sum_mul ..
      _ ≤ ∑ D ∈ small, edgeCount G D (univ \ D) := sum_le_sum fun D hD ↦
        small_block_outgoing G k d hdeg D (le_of_lt (mem_filter.mp hD).2)
      _ ≤ _ := sum_le_sum_of_subset hsmall
    calc
      _ = L ^ 50 * ((univ \ big.biUnion id).card * d) := by ac_rfl
      _ ≤ L ^ 50 * ∑ D ∈ P.parts, edgeCount G D (univ \ D) := Nat.mul_le_mul_left _ hout
      _ ≤ _ := (Nat.le_add_left _ _).trans hc

/-- Step 1 of the block construction. The estimates already hold for `2 ≤ L`. -/
theorem exists_cutDense_blocks (L : ℕ) (hL : 2 ≤ L)
    (hn : Fintype.card V ≤ L ^ 10001) (hdeg : ∀ v, L ^ 9999 ≤ G.degree v) :
    ∃ parts : Finset (Finset V), (parts : Set (Finset V)).PairwiseDisjoint id ∧
      parts.card ≤ L ^ 4 ∧ (univ \ parts.biUnion id).card ≤ L ^ 9960 ∧
      ∀ D ∈ parts, L ^ 9998 ≤ D.card ∧ CutDense G L D := by
  have hpos : 0 < L := by omega
  have hmin (v : V) : L ^ 9998 + L ^ 9998 ≤ G.degree v := calc
    _ = L ^ 9998 * 2 := (Nat.mul_two _).symm
    _ ≤ L ^ 9998 * L := Nat.mul_le_mul_left _ hL
    _ = L ^ 9999 := by rw [← pow_succ]
    _ ≤ _ := hdeg v
  obtain ⟨parts, hdisj, hcount, hmiss, hd⟩ :=
    exists_large_cutDense_parts G L (L ^ 9998) (L ^ 9998) hmin
  refine ⟨parts, hdisj, ?_, ?_, hd⟩
  · have h3 : parts.card ≤ L ^ 3 := by
      apply Nat.le_of_mul_le_mul_right (c := L ^ 9998) _ (Nat.pow_pos hpos)
      calc
        _ ≤ Fintype.card V := hcount
        _ ≤ L ^ 10001 := hn
        _ = L ^ 3 * L ^ 9998 := by rw [← pow_add]
    exact h3.trans (Nat.pow_le_pow_right hpos (by decide : 3 ≤ 4))
  · apply Nat.le_of_mul_le_mul_right (c := L ^ 9998 * L ^ 50) _
      (Nat.mul_pos (Nat.pow_pos hpos) (Nat.pow_pos hpos))
    calc
      _ ≤ (Fintype.card V) ^ 2 := hmiss
      _ ≤ (L ^ 10001) ^ 2 := Nat.pow_le_pow_left hn 2
      _ = L ^ 20002 := by rw [← pow_mul]
      _ ≤ L ^ (9960 + (9998 + 50)) := by apply pow_le_pow_right₀ hpos; decide
      _ = _ := by rw [pow_add, pow_add L 9998 50]

end Erdos184.Blocks
