import Submission.Statements

/-! # Collapsing a disjoint family of clusters

Induct on the family on the contracted graph, then lift the head cluster with the
other clusters' reservoir edges already in place. Those edges lie wholly outside
the head cluster's low set, so they do not change its odd centers.
-/

namespace EG
open Finset

namespace Bulk

/-- Cut density only tests pairs of distinct vertices. Removing diagonal edges lets
us put recursive reservoir edges back into a graph satisfying `On`. -/
private def withoutLoops (J : Edges) : Edges := J.filter fun e => ¬e.IsDiag

private theorem dense_withoutLoops {J : Edges} {A : Vert} {d : ℝ} (h : CutDense J A d) :
    CutDense (withoutLoops J) A d := by
  intro X hX
  have same (x : ℕ) (hx : x ∈ X) : nb (withoutLoops J) (A \ X) x = nb J (A \ X) x := by
    apply filter_congr
    intro y hy
    have hn : x ≠ y := fun he => (mem_sdiff.mp hy).2 (he ▸ hx)
    simp [withoutLoops, hn]
  have hc : ec (withoutLoops J) X (A \ X) = ec J X (A \ X) :=
    sum_congr rfl fun x hx => congrArg Finset.card (same x hx)
  rw [hc]
  exact h X hX

private theorem inside_withoutLoops (J : Edges) (T : Vert) :
    inside (withoutLoops J) T ⊆ inside J T := by
  classical
  intro e he
  obtain ⟨he, hs⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, hs⟩

/-- The charged edge for a portal incidence is an actual edge to the low set. -/
private theorem label_neighbor {F : Edges} {O L : Vert} {b : ℕ} (hb : b ∈ oddCenters F O L) :
    oddLabel F L b ∈ nb F L b := by
  classical
  have hn : (singlesAt F L b).Nonempty := (mem_filter.mp hb).2
  apply (Packets.pair_neighbors F L b).single_subset
  rw [oddLabel, dif_pos hn]
  exact min'_mem ..

private theorem on_collapse {F : Edges} {S O L : Vert} {z : ℕ}
    (h : On S F) (hz : z ∉ O) : On (insert z O) (collapse F O L z) := by
  classical
  intro e he
  rcases mem_union.mp he with hi | hs
  · obtain ⟨hf, ho⟩ := mem_filter.mp hi
    exact ⟨(h e hf).1, fun v hv => mem_insert_of_mem (ho v hv)⟩
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
    have hbO : b ∈ O := (mem_filter.mp hb).1
    exact ⟨fun hd => (ne_of_mem_of_not_mem hbO hz) (Sym2.mk_isDiag_iff.mp hd),
      Sym2.forall_mem_pair.mpr ⟨mem_insert_of_mem hbO, mem_insert_self ..⟩⟩

/-- Charge each stub to its labelled edge. The outside endpoint determines the
center, so none of these charges collide, nor are they retained inside edges. -/
private theorem card_collapse (F : Edges) {O L : Vert} (z : ℕ) (hd : Disjoint O L) :
    (collapse F O L z).card ≤ F.card := by
  classical
  have hc : (oddCenters F O L).card ≤ (F \ inside F O).card := by
    apply card_le_card_of_injOn (fun b => s(b, oddLabel F L b))
    · intro b hb
      obtain ⟨hl, he⟩ := mem_filter.mp (label_neighbor hb)
      exact mem_sdiff.mpr ⟨he, fun hi => Finset.disjoint_left.mp hd
        ((mem_filter.mp hi).2 _ (Sym2.mem_mk_right ..)) hl⟩
    · intro b hb c hc he
      rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · have hbO : b ∈ O := (mem_filter.mp hb).1
        exact (Finset.disjoint_left.mp hd (h ▸ hbO) (mem_filter.mp (label_neighbor hc)).1).elim
  calc
    _ ≤ (inside F O).card + (starEdges (oddCenters F O L) (fun _ => z)).card := card_union_le ..
    _ ≤ (inside F O).card + (F \ inside F O).card := Nat.add_le_add_left (card_image_le.trans hc) _
    _ = F.card := by
      rw [add_comm, card_sdiff_add_card_eq_card (show inside F O ⊆ F from filter_subset ..)]

/-- At a surviving vertex, all ordinary neighbors are old ones. The sole possible
new neighbor `z` can be charged to the discarded label at that vertex. -/
private theorem degree_collapse {F : Edges} {O L S : Vert} {z x : ℕ} (X : Vert)
    (hOS : O ⊆ S) (hLS : L ⊆ S) (hd : Disjoint O L) (hz : z ∉ O) (hx : x ∈ O) :
    (nb (collapse F O L z) X x).card ≤ (nb F S x).card := by
  classical
  have classify {y : ℕ} (hy : y ∈ nb (collapse F O L z) X x) :
      y ∈ nb F O x ∨ (x ∈ oddCenters F O L ∧ y = z) := by
    rcases mem_union.mp (mem_filter.mp hy).2 with hi | hs
    · obtain ⟨hf, ho⟩ := mem_filter.mp hi
      exact Or.inl (mem_filter.mpr ⟨ho y (Sym2.mem_mk_right ..), hf⟩)
    · obtain ⟨b, hb, he⟩ := mem_image.mp hs
      rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨_, h'⟩
      · exact Or.inr ⟨h ▸ hb, h'.symm⟩
      · exact ((ne_of_mem_of_not_mem hx hz) h'.symm).elim
  have hsub : nb F O x ⊆ nb F S x := filter_subset_filter _ hOS
  by_cases hc : x ∈ oddCenters F O L
  · obtain ⟨hl, he⟩ := mem_filter.mp (label_neighbor hc)
    have hnew : oddLabel F L x ∉ nb F O x := fun hn =>
      Finset.disjoint_left.mp hd (mem_filter.mp hn).1 hl
    calc
      _ ≤ (insert z (nb F O x)).card := card_le_card fun y hy =>
        (classify hy).elim mem_insert_of_mem (fun h => mem_insert.mpr (Or.inl h.2))
      _ ≤ (nb F O x).card + 1 := card_insert_le ..
      _ = (insert (oddLabel F L x) (nb F O x)).card := (card_insert_of_notMem hnew).symm
      _ ≤ _ := card_le_card (insert_subset (mem_filter.mpr ⟨hLS hl, he⟩) hsub)
  · exact card_le_card fun _ hy => hsub ((classify hy).resolve_right fun h => hc h.1)

private theorem collapse_disjoint {F J : Edges} {O L T : Vert} {z : ℕ}
    (h : Disjoint F (inside J T)) (hz : z ∉ T) : Disjoint (collapse F O L z) (inside J T) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he ht
  rcases mem_union.mp he with hi | hs
  · exact Finset.disjoint_left.mp h (mem_filter.mp hi).1 ht
  · obtain ⟨b, _, rfl⟩ := mem_image.mp hs
    exact hz ((mem_filter.mp ht).2 z (Sym2.mem_mk_right ..))

/-- A vertex outside the support of `R` sees only `F`, in any ambient set. -/
private theorem nb_union_outside {F R : Edges} {T : Vert} {x : ℕ} (X : Vert)
    (hr : ∀ e ∈ R, ∀ v ∈ e, v ∈ T) (hx : x ∉ T) : nb (F ∪ R) X x = nb F X x := by
  apply filter_congr
  intro y _
  have hn : s(x,y) ∉ R := fun he => hx (hr _ he x (Sym2.mem_mk_left ..))
  simp [hn]

/-- Adding edges wholly outside the low set commutes with the collapse. The
pairings need not be compared: nonemptiness of the leftover singleton depends
only on the cardinality of the unchanged low neighborhood. -/
private theorem collapse_union {F R : Edges} {O L : Vert} (z : ℕ) (hd : Disjoint O L)
    (hr : ∀ e ∈ R, ∀ v ∈ e, v ∈ O) : collapse (F ∪ R) O L z = collapse F O L z ∪ R := by
  classical
  have hn (b : ℕ) : nb (F ∪ R) L b = nb F L b := by
    apply filter_congr
    intro y hy
    have hnot : s(b,y) ∉ R := fun he => Finset.disjoint_left.mp hd
      (hr _ he y (Sym2.mem_mk_right ..)) hy
    simp [hnot]
  have hc : oddCenters (F ∪ R) O L = oddCenters F O L := by
    ext b
    simp only [oddCenters, mem_filter, ← card_pos, singlesAt,
      Packets.NeighborPairing.card_single, hn]
  have hi : inside (F ∪ R) O = inside F O ∪ R := by
    simp only [inside, filter_union, filter_true_of_mem hr]
  rw [collapse, collapse, hc, hi, Finset.union_right_comm]

end Bulk

open Bulk in
/-- Lift the single-cluster collapse along a disjoint family. The reservoir degree
budget is a maximum over the clusters, not a sum. -/
theorem bulk_of_collapse (localCollapse : CollapseLemma) : BulkLemma := by
  classical
  intro S H P F J D B a hOn hp hall
  wlog hJ : ∀ e ∈ J, ¬e.IsDiag generalizing J with reduce
  · obtain ⟨W, Q, U, hw, hq, hs, hu, hd, hc⟩ := reduce (withoutLoops J) (by
      intro A hA
      obtain ⟨hAS, hb, hden, hdis, hdeg⟩ := hall A hA
      exact ⟨hAS, hb, dense_withoutLoops hden, hdis.mono_right (inside_withoutLoops ..), hdeg⟩)
      (fun _ he => (mem_filter.mp he).2)
    exact ⟨W, Q, U, hw, hq, hs, hu.trans (biUnion_mono fun _ _ => inside_withoutLoops ..), hd, hc⟩
  induction P using Finset.induction_on generalizing S F with
  | empty =>
    refine ⟨S, F, ∅, hOn, le_rfl, by simp, by simp, ?_, by simp⟩
    intro X x
    have ha : 0 ≤ max a 0 := le_max_right ..
    simp [nb]
    positivity
  | @insert A P ha ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha] at hp
    have rest (C : Vert) (hC : C ∈ P) := hall C (mem_insert_of_mem hC)
    obtain ⟨hAS, hb, hden, hdis, hdeg⟩ := hall A (mem_insert_self ..)
    by_cases hempty : A \ H = ∅
    · obtain ⟨W, Q, U, hw, hq, hs, hu, hd, hc⟩ := ih S F hOn hp.1 rest
      refine ⟨W, Q, U, hw, hq, ?_, ?_, hd, ?_⟩
      · rw [sum_insert ha, hempty, card_empty, zero_add, card_insert_of_notMem ha]
        omega
      · rw [biUnion_insert]
        exact hu.trans (subset_union_right ..)
      · rw [sum_insert ha]
        omega
    let L := A \ H
    let O := S \ L
    obtain ⟨z, hz⟩ := S.exists_notMem
    let W₀ := insert z O
    let Q₀ := collapse F O L z
    have hLS : L ⊆ S := sdiff_subset.trans hAS
    have hOS : O ⊆ S := sdiff_subset
    have hzO : z ∉ O := fun h => hz (hOS h)
    have hOL : Disjoint O L := sdiff_disjoint
    have hsize : W₀.card + L.card = S.card + 1 := by
      have hsum : O.card + L.card = S.card := card_sdiff_add_card_eq_card hLS
      rw [show W₀.card = O.card + 1 from card_insert_of_notMem hzO]
      omega
    have hW₀ : W₀.card ≤ S.card := by
      have hpos : 0 < L.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
      omega
    have outside (C : Vert) (hC : C ∈ P) : C ⊆ O := by
      intro x hx
      exact mem_sdiff.mpr ⟨(rest C hC).1 hx, fun hl =>
        Finset.disjoint_left.mp (hp.2 C hC) (mem_sdiff.mp hl).1 hx⟩
    -- Recurse on the contraction: none of the remaining clusters contains the portal.
    obtain ⟨W, Q, R, hw, hq, hs, hr, hdR, hcR⟩ := ih W₀ Q₀ (on_collapse hOn hzO) hp.1 (by
      intro C hC
      obtain ⟨hCS, hbudget, hdense, hD, hdegree⟩ := rest C hC
      refine ⟨(outside C hC).trans (subset_insert ..), hbudget, hdense,
        collapse_disjoint hD (fun h => hz (hCS (mem_sdiff.mp h).1)), ?_⟩
      intro x hx
      exact (degree_collapse W₀ hOS hLS hOL hzO (outside C hC (mem_sdiff.mp hx).1)).trans
        (hdegree x hx))
    -- All reservoir edges returned by this call are ordinary edges supported on O.
    have hROn : On O R := by
      intro e he
      obtain ⟨C, hC, hin⟩ := mem_biUnion.mp (hr he)
      obtain ⟨hj, hl⟩ := mem_filter.mp hin
      exact ⟨hJ e hj, fun v hv => outside C hC (mem_sdiff.mp (hl v hv)).1⟩
    have rSupp : ∀ e ∈ R, ∀ v ∈ e, v ∈ O := fun e he => (hROn e he).2
    have liftedOn : On S (F ∪ R) := by
      intro e he
      rcases mem_union.mp he with hf | hr'
      · exact hOn e hf
      · exact ⟨(hROn e hr').1, fun v hv => hOS (rSupp e hr' v hv)⟩
    have sep : Disjoint R (inside J L) := Finset.disjoint_left.mpr fun e hr' hi =>
      Finset.disjoint_left.mp hOL (rSupp e hr' _ e.out_fst_mem) ((mem_filter.mp hi).2 _ e.out_fst_mem)
    have notOutside {x : ℕ} (hx : x ∈ L) : x ∉ O := fun ho => (mem_sdiff.mp ho).2 hx
    obtain ⟨T, ht, hcT⟩ := localCollapse S A H (F ∪ R) J z D B a liftedOn hAS hz hb hden
      (Finset.disjoint_union_left.mpr ⟨hdis, sep⟩) (fun x hx => by
        rw [nb_union_outside S rSupp (notOutside hx)]
        exact hdeg x hx)
    change cost ((F ∪ R) ∪ T) ≤ cost (collapse (F ∪ R) O L z) + 10 * A.card at hcT
    rw [collapse_union z hOL rSupp] at hcT
    change cost ((F ∪ R) ∪ T) ≤ cost (Q₀ ∪ R) + 10 * A.card at hcT
    refine ⟨W, Q, T ∪ R, hw, hq.trans (card_collapse F z hOL), ?_, ?_, ?_, ?_⟩
    · rw [sum_insert ha, card_insert_of_notMem ha]
      change W.card + (L.card + _) ≤ _
      omega
    · rw [biUnion_insert]
      exact union_subset_union ht.1 hr
    · rw [max_eq_left hb.apos.le] at hdR ⊢
      have pay {n : ℕ} (hn : n ≤ S.card) : 3 * a * n / 10 ≤ 3 * a * S.card / 10 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (mul_nonneg (by norm_num) hb.apos.le))
          (by norm_num)
      intro X x
      by_cases hx : x ∈ L
      · rw [nb_union_outside X rSupp (notOutside hx)]
        exact (ht.2 X x).trans (pay (card_le_card hAS))
      · have tSupp : ∀ e ∈ T, ∀ v ∈ e, v ∈ L := fun _ he => (mem_filter.mp (ht.1 he)).2
        rw [Finset.union_comm T R, nb_union_outside X tSupp hx]
        exact (hdR X x).trans (pay hW₀)
    · rw [Finset.union_comm T R, ← Finset.union_assoc, sum_insert ha]
      omega

end EG
