import Submission.Interfaces

/-!
# Routing the connectors of a ring plan

Each partition part receives just the requests assigned to it. Within that list the
color of a request is its block, whose vertices and earlier connector supports are
reserved. The lists are indexed by the original labels, not by pairs of endpoints:
requests from different blocks are allowed to have the same endpoints.

`RingPlan.exists_linkage` returns a `RingPlan.Linkage`. Its union of footprints
is `Linkage.K`, bounded pointwise in degree and supported on the original `W`.
-/

open SimpleGraph Finset

namespace EG184

variable {V : Type*} {F H : SimpleGraph V}

/-- The cyclic successor permutes the pieces, also when the size is one. -/
theorem RingBlock.next_bijective (D : RingBlock F) : Function.Bijective D.next := by
  apply Finite.injective_iff_bijective.mp
  intro j k h
  have hmod : j.val + 1 ≡ k.val + 1 [MOD D.size] := congrArg Fin.val h
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod).eq_of_lt_of_lt j.isLt k.isLt)

private theorem piece_index_eq (D : RingBlock F) {j k : Fin D.size} {z : V}
    (hj : z ∈ (D.path j).walk.support) (hk : z ∈ (D.path k).walk.support) : j = k := by
  classical
  by_contra h
  exact List.disjoint_toFinset_iff_disjoint.mp (D.separate h) hj hk

private theorem opposite_ends_ne (D : RingBlock F) (j k : Fin D.size) :
    (D.path j).dst ≠ (D.path k).src := by
  intro he
  have hjk : j = k := piece_index_eq D (D.path j).walk.end_mem_support (by
    rw [he]; exact (D.path k).walk.start_mem_support)
  subst k
  exact (D.nontriv j).symm he

namespace RingPlan

open Routing

variable {W : Finset V} {P} (T : RingPlan F W P)

/-- The two terminals of a connector are distinct, even for a one-piece block. -/
theorem exits_ne_entries (a : T.Labels) : T.exits a ≠ T.entries a :=
  opposite_ends_ne _ _ _

/-- Within one block the terminal pairs are disjoint, including exit-entry comparisons. -/
theorem terminals_separate {a b : T.Labels} (hne : a ≠ b) (hc : a.1 = b.1) {z : V}
    (ha : z = T.exits a ∨ z = T.entries a) (hb : z = T.exits b ∨ z = T.entries b) : False := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  change i = k at hc
  subst k
  have hjl : j ≠ l := fun e => hne (congrArg (Sigma.mk i) e)
  let D := T.block i
  change z = (D.path j).dst ∨ z = (D.path (D.next j)).src at ha
  change z = (D.path l).dst ∨ z = (D.path (D.next l)).src at hb
  rcases ha with rfl | rfl <;> rcases hb with he | he
  · exact hjl (piece_index_eq D (D.path j).walk.end_mem_support (by
      rw [he]; exact (D.path l).walk.end_mem_support))
  · exact opposite_ends_ne D _ _ he
  · exact opposite_ends_ne D _ _ he.symm
  · exact hjl (D.next_bijective.injective (piece_index_eq D (D.path (D.next j)).walk.start_mem_support
      (by rw [he]; exact (D.path (D.next l)).walk.start_mem_support)))

private theorem end_in_block {a : T.Labels} {z : V} (h : z = T.exits a ∨ z = T.entries a) :
    z ∈ (T.block a.1).vertices := by
  classical
  rcases h with rfl | rfl
  · exact mem_biUnion.mpr ⟨_, mem_univ _, List.mem_toFinset.mpr ((T.block a.1).path a.2).walk.end_mem_support⟩
  · exact mem_biUnion.mpr ⟨_, mem_univ _, List.mem_toFinset.mpr
      ((T.block a.1).path ((T.block a.1).next a.2)).walk.start_mem_support⟩

open Classical in
private abbrev part (a : T.Labels) : ↥P.parts := ⟨_, T.member a.1 a.2⟩

open Classical in
private noncomputable def requests (C : ↥P.parts) : List T.Labels :=
  (univ.filter fun a : T.Labels => part T a = C).toList

open Classical in
private theorem mem_requests (C : ↥P.parts) (a : T.Labels) : a ∈ requests T C ↔ part T a = C := by
  simp [requests]

open Classical in
private noncomputable abbrev policy : T.Labels → List (Leg H T.exits T.entries) → Finset V :=
  colorExtra Sigma.fst (fun a : T.Labels => (T.block a.1).vertices)

/-- Count a predicate on any repetition-free list by enclosing its fiber in a finset. -/
private theorem count_bound {α : Type*} (l : List α) (hn : l.Nodup) (p : α → Bool) (S : Finset α)
    (h : ∀ a, p a = true → a ∈ S) : l.countP p ≤ S.card := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter p)]
  exact card_le_card fun a ha => h a (List.mem_filter.mp (List.mem_toFinset.mp ha)).2

open Classical in
private theorem request_load (C : ↥P.parts) (z : V) :
    endLoad T.exits T.entries (requests T C) z ≤ T.load z := by
  apply count_bound _ (nodup_toList _) _ _
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, (of_decide_eq_true ha).imp Eq.symm Eq.symm⟩

private theorem count_block (l : List T.Labels) (hn : l.Nodup) (i : Fin T.count) :
    (l.countP fun a => a.1 = i) ≤ (T.block i).size := by
  let S := univ.image fun j : Fin (T.block i).size => (⟨i, j⟩ : T.Labels)
  calc
    _ ≤ S.card := by
      apply count_bound _ hn
      rintro ⟨k, j⟩ hk
      obtain rfl : k = i := of_decide_eq_true hk
      exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
    _ ≤ _ := card_image_le.trans (by simp)

variable [Fintype V]

open Classical in
/-- One invocation of the greedy router. Its integer exclusion budget can use the
floor: the excluded set has integer size, so no slack is needed in the real bounds. -/
private theorem route_part [DecidableRel H.Adj] {k s δ L A : ℝ} {Pcount w B vcount : ℕ}
    (hpart : IsClusterPartition H P k s δ) (C : ↥P.parts) (hδ : 0 < δ)
    (hL : 6 * (C.val.card : ℝ) / δ + 2 ≤ L) (hA : 0 < A)
    (hP : Fintype.card T.Labels ≤ Pcount) (hw : ∀ z, T.load z ≤ w)
    (hB : ∀ i, (T.block i).size ≤ B) (hv : ∀ i, (T.block i).vertices.card ≤ vcount)
    (hsafe : 2 * Pcount * L / A + (vcount + B * (L + 1)) + (A + 2 + w) < s)
    (hbudget : 2 * Pcount * L / A + (vcount + B * (L + 1)) + (A + 2 + w) ≤ δ / 2) :
    ∃ ps, Routed C L A (policy T (H := H)) (requests T C) ps ∧
      ((used ps).maxDegree : ℝ) ≤ A + 2 + w := by
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 6 * (C.val.card : ℝ) / δ + 2).trans hL
  let m : ℝ := vcount + B * (L + 1)
  have hm : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le (by dsimp [m]; positivity)
  apply exists_routing (requests T C) T.exits T.entries (policy T)
    (P := Pcount) (M := ⌊m⌋₊) (w := w) (expands_of_cutExpands (hpart.expands C C.property))
    (hpart.degree C C.property) hδ hL hA
  · rw [requests, length_toList]
    exact (card_le_univ _).trans hP
  · intro a ha
    have he := congrArg Subtype.val ((mem_requests T C a).mp ha)
    exact he ▸ T.ends a.1 a.2
  · exact fun z => (request_load T C z).trans (hw z)
  · intro ps a hprefix hhist
    have hpre := ((ps.map Leg.request).prefix_append [a]).trans hprefix
    have hn := hpre.sublist.nodup (nodup_toList _)
    have hc := (count_block T _ hn a.1).trans (hB a.1)
    apply Nat.le_floor
    calc
      _ ≤ _ := card_colorExtra_le Sigma.fst (fun b : T.Labels => (T.block b.1).vertices) a hhist.short_of_mem
      _ ≤ m := add_le_add (by exact_mod_cast hv a.1)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  · exact (add_le_add (add_le_add le_rfl hm) le_rfl).trans_lt hsafe
  · exact (add_le_add (add_le_add le_rfl hm) le_rfl).trans hbudget

omit [Fintype V] in
/-- Recover a dependently typed walk by its label in the router's output. Eliminating the
label equality here means downstream statements concern the actual walk, with no casts. -/
private theorem walk_of_label {ps : List (Leg H T.exits T.entries)} {a : T.Labels}
    (ha : a ∈ ps.map Leg.request) :
    ∃ (q : H.Walk (T.exits a) (T.entries a)) (hp : q.IsPath), ⟨a, q, hp⟩ ∈ ps := by
  obtain ⟨⟨b, p, hp⟩, ht, he⟩ := List.mem_map.mp ha
  cases he
  exact ⟨p, hp, ht⟩

private theorem step_of_mem {C : Finset V} {L A : ℝ} {ps : List (Leg H T.exits T.entries)}
    (h : HistoryOK C L A (policy T) ps) {t} (ht : t ∈ ps) :
    ∃ pre, StepOK C L A (policy T) pre t := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
  exact ⟨_, h.step j j.isLt⟩

/-- Only internal vertices are tested by `colorExtra`. If a common vertex is an end of
the later leg, use the earlier leg's base avoidance and distinctness of terminals. -/
private theorem ordered_separation {C : Finset V} {L A : ℝ} {ps : List (Leg H T.exits T.entries)}
    (h : HistoryOK C L A (policy T) ps) {j k : Fin ps.length} (hjk : j < k)
    (hne : (ps.get j).request ≠ (ps.get k).request) (hc : (ps.get j).request.1 = (ps.get k).request.1) :
    (ps.get j).walk.support.Disjoint (ps.get k).walk.support := by
  classical
  let a := (ps.get j).request
  let b := (ps.get k).request
  intro z hzj hzk
  by_cases hb : z = T.exits b ∨ z = T.entries b
  · by_cases ha : z = T.exits a ∨ z = T.entries a
    · exact T.terminals_separate hne hc ha hb
    · have hzv : z ∈ (T.block a.1).vertices := hc ▸ end_in_block T hb
      exact ((h.step j j.isLt).color_fresh hzj (fun e => ha (.inl e)) (fun e => ha (.inr e))).1 hzv
  · have hmem : ps.get j ∈ ps.take k := List.mem_take_iff_getElem.mpr
      ⟨j.val, lt_min hjk j.isLt, rfl⟩
    exact ((h.step k k.isLt).color_fresh hzk (fun e => hb (.inl e)) (fun e => hb (.inr e))).2 _ hmem hc hzj

private theorem disjoint_of_mem {C : Finset V} {L A : ℝ} {ps : List (Leg H T.exits T.entries)}
    (h : HistoryOK C L A (policy T) ps) {t u} (ht : t ∈ ps) (hu : u ∈ ps) (hne : t.request ≠ u.request) :
    Disjoint t.walk.edgeSet u.walk.edgeSet ∧
      (t.request.1 = u.request.1 → t.walk.support.Disjoint u.walk.support) := by
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hu
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact ⟨h.disjoint.rel_get_of_lt hjk, ordered_separation T h hjk hne⟩
  · exact (hne rfl).elim
  · exact ⟨(h.disjoint.rel_get_of_lt hkj).symm, fun hc => (ordered_separation T h hkj hne.symm hc.symm).symm⟩

open Classical in
/-- Certificates for the labelled walks. The five fields `isPath`, `disjointF`,
`pairwise`, `avoid`, `separate` are the arguments to `RingPlan.fits` (in `Rings`). -/
structure Linkage (H : SimpleGraph V) (L A : ℝ) (w : ℕ) where
  q (a : T.Labels) : H.Walk (T.exits a) (T.entries a)
  isPath : ∀ a, (q a).IsPath
  length_le : ∀ a, ((q a).length : ℝ) ≤ L
  inside : ∀ a z, z ∈ (q a).support → z ∈ T.cluster a.1 a.2
  disjointF : ∀ a, Disjoint (footprint (q a)) F
  pairwise : Pairwise fun a b => Disjoint (footprint (q a)) (footprint (q b))
  avoid : ∀ a z, z ∈ (q a).support → z ≠ T.exits a → z ≠ T.entries a → z ∉ (T.block a.1).vertices
  separate : ∀ i, Pairwise fun j k : Fin (T.block i).size =>
    Disjoint (q ⟨i, j⟩).support.toFinset (q ⟨i, k⟩).support.toFinset
  degree_le : ∀ z, ((⨆ a, footprint (q a)).degree z : ℝ) ≤ A + 2 + w

namespace Linkage

variable {T} {L A : ℝ} {w : ℕ} (J : T.Linkage H L A w)

/-- The union of the actual connector footprints (definitionally `T.connectorGraph J.q`
when `Submission.Rings` is imported). -/
noncomputable abbrev K : SimpleGraph V := ⨆ a, footprint (J.q a)

theorem le_core : J.K ≤ H := iSup_le fun a => (J.q a).toSubgraph.spanningCoe_le

theorem disjoint_F : Disjoint J.K F := iSup_disjoint_iff.mpr J.disjointF

theorem support_subset : J.K.support ⊆ (W : Set V) := by
  classical
  intro z hz
  obtain ⟨y, hzy⟩ := (mem_support J.K).mp hz
  obtain ⟨a, ha⟩ := iSup_adj.mp hzy
  exact P.subset (T.member a.1 a.2) (J.inside a z ((J.q a).mem_support_of_adj_toSubgraph ha))

open Classical in
/-- Connectors routed in different parts have disjoint *whole* supports, regardless of color. -/
theorem disjoint_support_of_ne_cluster {a b : T.Labels} (h : T.cluster a.1 a.2 ≠ T.cluster b.1 b.2) :
    Disjoint (J.q a).support.toFinset (J.q b).support.toFinset :=
  List.disjoint_toFinset_iff_disjoint.mpr fun z ha hb => h (P.eq_of_mem_parts
    (T.member a.1 a.2) (T.member b.1 b.2) (J.inside a z ha) (J.inside b z hb))

theorem edgeSets_disjoint : Pairwise fun a b => Disjoint (J.q a).edgeSet (J.q b).edgeSet := by
  intro a b hne
  simpa only [footprint_edgeSet] using disjoint_edgeSet.mpr (J.pairwise hne)

end Linkage

open Classical in
/-- At a non-isolated vertex, *all* incident connectors belong to a single part.
Thus the global degree costs one local degree bound, not a sum over the parts. -/
private theorem degree_union_le (q : (a : T.Labels) → H.Walk (T.exits a) (T.entries a))
    (D : ↥P.parts → SimpleGraph V) (b : ℝ) (hb : 0 ≤ b)
    (hin : ∀ a z, z ∈ (q a).support → z ∈ T.cluster a.1 a.2)
    (hle : ∀ a, footprint (q a) ≤ D (part T a)) (hd : ∀ C z, ((D C).degree z : ℝ) ≤ b) (z : V) :
    ((⨆ a, footprint (q a)).degree z : ℝ) ≤ b := by
  let K := ⨆ a, footprint (q a)
  change (K.degree z : ℝ) ≤ b
  by_cases hz : z ∈ K.support
  · obtain ⟨y, hy⟩ := (mem_support K).mp hz
    obtain ⟨a, ha⟩ := iSup_adj.mp hy
    have hza := hin a z ((q a).mem_support_of_adj_toSubgraph ha)
    have hsub : K.neighborFinset z ⊆ (D (part T a)).neighborFinset z := by
      intro v hv
      obtain ⟨c, hc⟩ := iSup_adj.mp ((K.mem_neighborFinset _ _).mp hv)
      have he : part T c = part T a := Subtype.ext (P.eq_of_mem_parts
        (T.member c.1 c.2) (T.member a.1 a.2) (hin c z ((q c).mem_support_of_adj_toSubgraph hc)) hza)
      exact ((D (part T a)).mem_neighborFinset _ _).mpr (he ▸ hle c hc)
    have hdeg : K.degree z ≤ (D (part T a)).degree z := card_le_card hsub
    exact (show (K.degree z : ℝ) ≤ (D (part T a)).degree z by exact_mod_cast hdeg).trans (hd _ z)
  · rw [(K.degree_eq_zero_iff_notMem_support z).mpr hz, Nat.cast_zero]
    exact hb

open Classical in
/-- Link every gap of a ring plan, routing each part independently in the core `H`.
No `F`-edge is internal to a part. `Pcount` bounds the total number of gaps; `B`
and `vcount` bound respectively the pieces and the occupied vertices in one block.
`w` counts *labels* with an end at the vertex, not distinct pairs of endpoints.

For `J` obtained by `obtain ⟨J⟩ := T.exists_linkage ...`, the consumed graph is `J.K`;
use `J.le_core`, `J.support_subset` and `J.degree_le` for its bounds. -/
theorem exists_linkage [DecidableRel H.Adj] {k s δ L A : ℝ} {Pcount w B vcount : ℕ}
    (hpart : IsClusterPartition H P k s δ)
    (hout : ∀ C ∈ P.parts, ∀ ⦃x y : V⦄, x ∈ C → y ∈ C → ¬ F.Adj x y)
    (hδ : 0 < δ) (hL : ∀ C ∈ P.parts, 6 * (C.card : ℝ) / δ + 2 ≤ L) (hA : 0 < A)
    (hP : Fintype.card T.Labels ≤ Pcount) (hw : ∀ z, T.load z ≤ w)
    (hB : ∀ i, (T.block i).size ≤ B) (hv : ∀ i, (T.block i).vertices.card ≤ vcount)
    (hsafe : 2 * Pcount * L / A + (vcount + B * (L + 1)) + (A + 2 + w) < s)
    (hbudget : 2 * Pcount * L / A + (vcount + B * (L + 1)) + (A + 2 + w) ≤ δ / 2) :
    Nonempty (T.Linkage H L A w) := by
  choose ps routed cap using fun C : ↥P.parts =>
    route_part T hpart C hδ (hL C C.property) hA hP hw hB hv hsafe hbudget
  have labels (a : T.Labels) : a ∈ (ps (part T a)).map Leg.request := by
    rw [(routed _).labels]
    exact (mem_requests T _ a).mpr rfl
  choose q hp hm using fun a => walk_of_label T (labels a)
  choose pre step using fun a => step_of_mem T (routed (part T a)).toHistoryOK (hm a)
  have hin (a : T.Labels) (z : V) (hz : z ∈ (q a).support) : z ∈ T.cluster a.1 a.2 := (step a).inside z hz
  have common {a b : T.Labels} {z : V} (ha : z ∈ (q a).support) (hb : z ∈ (q b).support) :
      part T a = part T b := Subtype.ext (P.eq_of_mem_parts (T.member a.1 a.2) (T.member b.1 b.2)
        (hin a z ha) (hin b z hb))
  have together {a b : T.Labels} (hne : a ≠ b) (he : part T a = part T b) :
      Disjoint (q a).edgeSet (q b).edgeSet ∧ (a.1 = b.1 → (q a).support.Disjoint (q b).support) := by
    apply disjoint_of_mem T (routed (part T b)).toHistoryOK (t := ⟨a, q a, hp a⟩) _ (hm b) hne
    rw [← he]; exact hm a
  refine ⟨{ q := q, isPath := hp, length_le := fun a => (step a).short, inside := hin,
            disjointF := ?_, pairwise := ?_, avoid := ?_, separate := ?_, degree_le := ?_ }⟩
  · intro a
    exact SimpleGraph.disjoint_left.mpr fun x y hxy => hout _ (T.member a.1 a.2)
      (hin a x ((q a).mem_support_of_adj_toSubgraph hxy)) (hin a y ((q a).mem_support_of_adj_toSubgraph hxy.symm))
  · intro a b hne
    by_cases he : part T a = part T b
    · apply disjoint_edgeSet.mp
      simpa only [footprint_edgeSet] using (together hne he).1
    · exact SimpleGraph.disjoint_left.mpr fun _ _ ha hb => he <| common
        ((q a).mem_support_of_adj_toSubgraph ha) ((q b).mem_support_of_adj_toSubgraph hb)
  · exact fun a _ hz hx hy => ((step a).color_fresh hz hx hy).1
  · intro i j k hjk
    have hne : (⟨i, j⟩ : T.Labels) ≠ ⟨i, k⟩ := fun e => hjk (eq_of_heq (Sigma.mk.inj e).2)
    exact List.disjoint_toFinset_iff_disjoint.mpr fun _ hj hk => ((together hne (common hj hk)).2 rfl) hj hk
  · apply degree_union_le T q (fun C => used (ps C)) _ (by positivity) hin
    · intro a
      apply edgeSet_subset_edgeSet.mp
      rw [footprint_edgeSet]
      exact fun e he => mem_used_edgeSet.mpr ⟨_, hm a, he⟩
    · intro C z
      exact (show ((used (ps C)).degree z : ℝ) ≤ (used (ps C)).maxDegree by
        exact_mod_cast (used (ps C)).degree_le_maxDegree z).trans (cap C)

end RingPlan
end EG184
