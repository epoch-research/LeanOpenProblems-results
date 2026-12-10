import Submission.EG.HeavyBlocks

/-! # The interblock budget and exact vertex and edge ledgers -/

namespace EG.Heavy
open Cores

variable {S A B D : VSet} {E U : Edges} {C : Finset VSet} {q h : ℝ}

private theorem unique_core (hc : Family S E h C) (ha : A ∈ C) (hb : B ∈ C)
    {x : ℕ} (hx : x ∈ A) (hy : x ∈ B) : A = B :=
  by_contra fun hn => Finset.disjoint_left.mp (hc.disj ha hb hn) hx hy

private theorem reachable_of_vertex (hc : Family S E h C) {I : VSet} (ha : A ∈ C) {x : ℕ}
    (hx : x ∈ A) (hD : x ∈ support (component E C q I)) : (graph E C q).Reachable I A := by
  obtain ⟨J, hj, hxj⟩ := mem_support.mp hD
  obtain ⟨hj, hr⟩ := mem_component.mp hj
  rwa [unique_core hc ha hj hx hxj]

/-- Membership in `F` is exactly being an original edge whose endpoint cores
are in different components. -/
theorem interblock_iff (hc : Family S E h C) (ha : A ∈ C) (hb : B ∈ C)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B) : s(x,y) ∈ interblock E C q ↔
      s(x,y) ∈ E ∧ ¬ (graph E C q).Reachable A B := by
  rw [interblock, mem_remainder_iff]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, fun hr => h _ (component_block ha) (mem_inside_mk.mpr ⟨he, ?_, ?_⟩)⟩
    · exact subset_support (self_mem_component ha) hx
    · exact subset_support (mem_component.mpr ⟨hb, hr⟩) hy
  · rintro ⟨he, hr⟩
    refine ⟨he, ?_⟩
    intro D hD hi
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨_, hx', hy'⟩ := mem_inside_mk.mp hi
    exact hr ((reachable_of_vertex hc ha hx hx').symm.trans (reachable_of_vertex hc hb hy hy'))

theorem interblock_subset : interblock E C q ⊆ E := Finset.sdiff_subset

theorem interiors_subset (E : Edges) (C : Finset VSet) : interiors E C ⊆ E := by
  classical exact Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset ..

theorem core_interiors_subset : interiors E C ⊆ interiors E (blocks E C q) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨A, ha, he⟩ := mem_interiors.mp he
    obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp he
    have hs : A ⊆ support (component E C q A) := subset_support (self_mem_component ha)
    exact mem_interiors.mpr ⟨_, component_block ha, mem_inside_mk.mpr ⟨he, hs hx, hs hy⟩⟩

/-- No interblock edge uses any original core interior. -/
theorem interblock_disjoint : Disjoint (interblock E C q) (interiors E C) :=
  Finset.sdiff_disjoint.mono_right core_interiors_subset

/-- An edge in a different-component pair is light. -/
theorem light_of_not_reachable (ha : A ∈ C) (hb : B ∈ C) (hr : ¬ (graph E C q).Reachable A B) :
    (cross E A B : ℝ) < q := by
  have hn : A ≠ B := fun eq => hr (eq ▸ SimpleGraph.Reachable.rfl)
  exact lt_of_not_ge fun h => hr (SimpleGraph.Adj.reachable (G := graph E C q) ⟨ha, hb, hn, h⟩)

/-- The ordered pair budget. This deliberately does not need a binomial factor. -/
theorem interblock_bound (hg : On S E) (hc : Family S E h C) (hs : support C = S) (hq : 0 ≤ q) :
    ((interblock E C q).card : ℝ) ≤ (C.card : ℝ)^2 * q := by
  classical
  let L (p : VSet × VSet) : Edges :=
    if (graph E C q).Reachable p.1 p.2 then ∅ else between E p.1 p.2
  have hsub : interblock E C q ⊆ (C ×ˢ C).biUnion L := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hF
      obtain ⟨hx, hy, _⟩ := hg (interblock_subset hF)
      rw [← hs] at hx hy
      obtain ⟨A, ha, hx⟩ := mem_support.mp hx
      obtain ⟨B, hb, hy⟩ := mem_support.mp hy
      obtain ⟨he, hr⟩ := (interblock_iff hc ha hb hx hy).mp hF
      apply Finset.mem_biUnion.mpr
      refine ⟨(A,B), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      simpa only [L, if_neg hr] using mem_between he hx hy
  calc
    _ ≤ ∑ p ∈ C ×ˢ C, ((L p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ C ×ˢ C, q := by
      apply Finset.sum_le_sum
      rintro ⟨A,B⟩ hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      by_cases hr : (graph E C q).Reachable A B
      · simpa [L, hr] using hq
      · simpa [L, hr] using (show ((between E A B).card : ℝ) ≤ q from
          (Nat.cast_le.mpr (card_between_le E A B)).trans (light_of_not_reachable ha hb hr).le)
    _ = _ := by simp [sq]

theorem vertex_partition (hc : Family S E h C) (hs : support C = S) :
    (blocks E C q).val.bind Finset.val = S.val :=
  (congrArg Finset.val (Finset.disjiUnion_eq_biUnion _ id (blocks_disjoint hc))).trans
    (congrArg Finset.val (support_blocks.trans hs))

theorem total_orders (hc : Family S E h C) (hs : support C = S) :
    ∑ D ∈ blocks E C q, D.card = S.card :=
  (Finset.card_biUnion (blocks_disjoint hc)).symm.trans (congrArg Finset.card (support_blocks.trans hs))

theorem residual_subset : residual E C q U ⊆ E := Finset.sdiff_subset

theorem on_residual_block (hg : On S E) (D : VSet) : On D (inside (residual E C q U) D) := by
  intro x y he
  obtain ⟨he, hx, hy⟩ := mem_inside_mk.mp he
  exact ⟨hx, hy, (hg (residual_subset he)).2.2⟩

theorem inside_residual (hd : D ∈ blocks E C q) : inside (residual E C q U) D = inside E D \ U := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hf (he : s(x,y) ∈ E) (hx : x ∈ D) (hy : y ∈ D) : s(x,y) ∉ interblock E C q :=
      fun hF => (mem_remainder_iff.mp hF).2 D hd (mem_inside_mk.mpr ⟨he, hx, hy⟩)
    simp only [mem_inside_mk, residual, Finset.mem_sdiff, Finset.mem_union]
    tauto

theorem core_supply_subset (ha : A ∈ C) : inside E A \ U ⊆ residual E C q U := by
  intro e he
  obtain ⟨hi, hu⟩ := Finset.mem_sdiff.mp he
  have hc := mem_interiors.mpr ⟨A, ha, hi⟩
  exact Finset.mem_sdiff.mpr ⟨interiors_subset E C hc, fun h => (Finset.mem_union.mp h).elim
    (fun hf => Finset.disjoint_left.mp interblock_disjoint hf hc) hu⟩

/-- All edges of a pair of *distinct* cores in the same block survive,
independently of which subset of the individual interiors was used. -/
theorem pair_survives (hc : Family S E h C) (hU : U ⊆ interiors E C) (ha : A ∈ C) (hb : B ∈ C)
    (hn : A ≠ B) (hr : (graph E C q).Reachable A B) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B)
    (he : s(x,y) ∈ E) : s(x,y) ∈ residual E C q U := by
  refine Finset.mem_sdiff.mpr ⟨he, ?_⟩
  intro hm
  rcases Finset.mem_union.mp hm with hf | hu
  · exact ((interblock_iff hc ha hb hx hy).mp hf).2 hr
  · obtain ⟨I, hi, heI⟩ := mem_interiors.mp (hU hu)
    obtain ⟨_, hxI, hyI⟩ := mem_inside_mk.mp heI
    exact hn ((unique_core hc ha hi hx hxI).trans (unique_core hc hb hi hy hyI).symm)

theorem residual_edges_disjoint (hc : Family S E h C) (J : Edges) :
    ((blocks E C q : Finset VSet) : Set VSet).PairwiseDisjoint (inside J) := by
  intro D hd T ht hn
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact fun hD hT => Finset.disjoint_left.mp (blocks_disjoint hc hd ht hn)
      (mem_inside_mk.mp hD).2.1 (mem_inside_mk.mp hT).2.1

theorem interiors_residual : interiors (residual E C q U) (blocks E C q) = residual E C q U := by
  apply Finset.Subset.antisymm (interiors_subset ..)
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hr
    have ⟨he, hn⟩ := Finset.mem_sdiff.mp hr
    have hi : s(x,y) ∈ interiors E (blocks E C q) := by
      by_contra h
      exact hn (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩))
    obtain ⟨D, hd, heD⟩ := mem_interiors.mp hi
    exact mem_interiors.mpr ⟨D, hd, mem_inside_mk.mpr ⟨hr, (mem_inside_mk.mp heD).2⟩⟩

theorem residual_partition (hc : Family S E h C) :
    (blocks E C q).val.bind (fun D => (inside (residual E C q U) D).val) = (residual E C q U).val :=
  (congrArg Finset.val (Finset.disjiUnion_eq_biUnion _ _ (residual_edges_disjoint hc _))).trans
    (congrArg Finset.val interiors_residual)

/-- Multiplicity exact: `F`, `U`, and the individual block residuals are
pairwise edge-disjoint and exhaust `E`. This has the `Cover` convention. -/
theorem edge_partition (hc : Family S E h C) (hU : U ⊆ interiors E C) :
    (interblock E C q).val + U.val + (blocks E C q).val.bind (fun D => (inside (residual E C q U) D).val) = E.val := by
  rw [residual_partition hc]
  have hd : Disjoint (interblock E C q) U := interblock_disjoint.mono_right hU
  have hfu := congrArg Finset.val (Finset.disjUnion_eq_union _ _ hd)
  change (interblock E C q).val + U.val = _ at hfu
  rw [hfu, add_comm]
  exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr (Finset.union_subset interblock_subset (hU.trans (interiors_subset E C))))

end EG.Heavy
