import Submission.EG184.CyclePack184
import Submission.EG184.LongCycle184

/-!
# Packing graphs of bounded circumference

The separator search keeps a simple path (the DFS stack). At its tip we discard
components until the remaining closed block is either of order in `[b,2 * b]`,
or connected and still larger. In the latter case we descend one edge. A
neighbor of the emitted block on the stack is among its first `t` vertices:
a more distant neighbor would close a long simple cycle.

We restart the search after removing an emitted block. Its piece contains its
incident edges in the current graph, not all edges induced by its enlarged
vertex set.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work

namespace DFS184

variable {V : Type*} {G : SimpleGraph V} {b t : ℕ}

/-- No edge in `R` goes from `A` to the rest of `R`. -/
private def ClosedIn (G : SimpleGraph V) (R A : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ R → G.Adj x y → y ∈ A

private theorem closed_trans {A B R : Finset V} (hA : ClosedIn G R A)
    (hB : ClosedIn G A B) (hBA : B ⊆ A) : ClosedIn G R B :=
  fun _ _ hx hy hxy ↦ hB hx (hA (hBA hx) hy hxy) hxy

/-- A disconnected induced graph splits into a nontrivial closed set and its complement. -/
private theorem disconnected_cut (R : Finset V)
    (h : ¬ (G.induce (R : Set V)).Preconnected) :
    ∃ S ⊆ R, S.Nonempty ∧ (R \ S).Nonempty ∧ ClosedIn G R S := by
  classical
  change ¬ ∀ x y, (G.induce (R : Set V)).Reachable x y at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  let S := R.filter fun z ↦ ∃ hz : z ∈ R, (G.induce (R : Set V)).Reachable u ⟨z, hz⟩
  have hu : u.val ∈ S := Finset.mem_filter.mpr ⟨u.prop, u.prop, .rfl⟩
  have hv : v.val ∉ S := fun hv ↦ huv (Finset.mem_filter.mp hv).2.choose_spec
  refine ⟨S, Finset.filter_subset _ _, ⟨_, hu⟩, ⟨_, Finset.mem_sdiff.mpr ⟨v.prop, hv⟩⟩, ?_⟩
  intro x y hx hy hxy
  obtain ⟨_, hxR, hr⟩ := Finset.mem_filter.mp hx
  have ha : (G.induce (R : Set V)).Adj ⟨x, hxR⟩ ⟨y, hy⟩ := hxy
  exact Finset.mem_filter.mpr ⟨hy, hy, hr.trans ha.reachable⟩

/-- A block minimal under the closed-set and lower-order constraints is small or connected:
otherwise one side of a nontrivial cut is still large enough. -/
private theorem closed_block (G : SimpleGraph V) (R : Finset V) (hR : b ≤ R.card) :
    ∃ A ⊆ R, b ≤ A.card ∧ ClosedIn G R A ∧
      (A.card ≤ 2 * b ∨ (G.induce (A : Set V)).Preconnected) := by
  classical
  by_cases hdone : R.card ≤ 2 * b ∨ (G.induce (R : Set V)).Preconnected
  · exact ⟨R, Finset.Subset.rfl, hR, fun _ _ _ hy _ ↦ hy, hdone⟩
  obtain ⟨S, hS, hne, hne', hcl⟩ := disconnected_cut R (fun hc ↦ hdone (.inr hc))
  have hsize := Finset.card_sdiff_add_card_eq_card hS
  have hbig : 2 * b < R.card := lt_of_not_ge (fun hs ↦ hdone (.inl hs))
  have side : ∃ T ⊆ R, b ≤ T.card ∧ T.card < R.card ∧ ClosedIn G R T := by
    by_cases hbS : b ≤ S.card
    · exact ⟨S, hS, hbS, by have := Finset.card_pos.mpr hne'; omega, hcl⟩
    · refine ⟨R \ S, Finset.sdiff_subset, by omega,
        by have := Finset.card_pos.mpr hne; omega, ?_⟩
      intro x y hx hy hxy
      exact Finset.mem_sdiff.mpr ⟨hy, fun hyS ↦ (Finset.mem_sdiff.mp hx).2
        (hcl hyS (Finset.mem_sdiff.mp hx).1 hxy.symm)⟩
  obtain ⟨T, hT, hbT, hlt, hTcl⟩ := side
  obtain ⟨A, hA, hbA, hAcl, hdone'⟩ := closed_block G T hbT
  exact ⟨A, hA.trans hT, hbA, closed_trans hTcl hAcl hA, hdone'⟩
termination_by R.card

/-- An edge from the start of a path to position `i ≥ 2` closes its prefix into
an `(i+1)`-cycle. For positions `0,1` we use `2 ≤ t` instead. -/
private theorem neighbor_index_lt (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t)
    {x r : V} {p : G.Walk x r} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length)
    (ha : G.Adj x (p.getVert i)) : i < t := by
  by_cases hshort : i < 2
  · omega
  let c := (p.take i).cons ha.symm
  have hlen : c.length = i + 1 := by simp [c, inf_eq_left.mpr hi]
  have hcy : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [c] using hp.take i, by omega⟩
  have := hc _ c hcy
  omega

/-- Reach the stack tip from `x` inside the connected block, and *then* follow
its stack. These two paths have no common vertex apart from the tip. -/
private theorem near_stack (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t)
    {A : Finset V} (hconn : (G.induce (A : Set V)).Preconnected)
    {v r x : V} {p : G.Walk v r} (hp : p.IsPath) (hv : v ∈ A) (hx : x ∈ A)
    (havoid : ∀ z ∈ p.support.tail, z ∉ A) {i : ℕ} (hi : i ≤ p.length)
    (ha : G.Adj x (p.getVert i)) : i < t := by
  obtain ⟨q', hq'⟩ := hconn.exists_isPath ⟨x, hx⟩ ⟨v, hv⟩
  let f := SimpleGraph.Embedding.induce (G := G) (A : Set V)
  let q : G.Walk x v := q'.map f.toHom
  have hq : q.IsPath := hq'.map f.injective
  have hsupport (z) (hz : z ∈ q.support) : z ∈ A := by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ((Walk.support_map _ _).symm ▸ hz :
      z ∈ q'.support.map f.toHom)
    exact w.prop
  have happ : (q.append p).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    exact ⟨hq.support_nodup, hp.support_nodup.tail,
      List.disjoint_left.mpr fun _ hz hzp ↦ havoid _ hzp (hsupport _ hz)⟩
  have hadj : G.Adj x ((q.append p).getVert (q.length + i)) := by
    simpa [Walk.getVert_append] using ha
  have hj := neighbor_index_lt ht hc happ (i := q.length + i) (by simpa using hi) hadj
  omega

/-- The vertices of `R \ S` needed as extra endpoints for the edges incident to `S` in `R`. -/
noncomputable def boundary (G : SimpleGraph V) (R S : Finset V) : Finset V :=
  (R \ S).filter fun y ↦ ∃ x ∈ S, G.Adj x y

private abbrev Batch (G : SimpleGraph V) (R : Finset V) (b t : ℕ) : Prop :=
  ∃ S ⊆ R, b ≤ S.card ∧ S.card ≤ 2 * b ∧ (boundary G R S).card ≤ t

/-- A nonempty closed block after deleting the tip in a connected set touches the tip. -/
private theorem touches_tip {A B : Finset V} {v : V}
    (hconn : (G.induce (A : Set V)).Preconnected) (hv : v ∈ A)
    (hB : B ⊆ A.erase v) (hne : B.Nonempty) (hcl : ClosedIn G (A.erase v) B) :
    ∃ w ∈ B, G.Adj w v := by
  obtain ⟨x, hx⟩ := hne
  have hvB : v ∉ B := fun hm ↦ (Finset.mem_erase.mp (hB hm)).1 rfl
  obtain ⟨q⟩ := hconn ⟨x, (Finset.mem_erase.mp (hB hx)).2⟩ ⟨v, hv⟩
  obtain ⟨d, _, hd, hd'⟩ := q.exists_boundary_dart {z | z.val ∈ B} hx hvB
  have hxy : G.Adj d.fst.val d.snd.val := d.adj
  have heq : d.snd.val = v := by
    by_contra h
    exact hd' (hcl hd (Finset.mem_erase.mpr ⟨h, d.snd.prop⟩) hxy)
  exact ⟨_, hd, heq ▸ hxy⟩

/-- Follow a chain of oversized connected blocks, maintaining the path of removed tips.
`hout` is relative to `R`, not to vertices removed in previous packing rounds. -/
private theorem search (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t)
    (R A : Finset V) (hAR : A ⊆ R) (hlarge : 2 * b < A.card)
    (hconn : (G.induce (A : Set V)).Preconnected)
    {v r : V} (p : G.Walk v r) (hp : p.IsPath) (hv : v ∈ A)
    (havoid : ∀ z ∈ p.support.tail, z ∉ A)
    (hout : ∀ ⦃x y⦄, x ∈ A → y ∈ R → y ∉ A → G.Adj x y → y ∈ p.support) :
    Batch G R b t := by
  classical
  have hrem : b ≤ (A.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨B, hB, hsize, hcl, hchoice⟩ := closed_block G (A.erase v) hrem
  have hBA : B ⊆ A := hB.trans (Finset.erase_subset v A)
  have hBout {x y} (hx : x ∈ B) (hy : y ∈ R) (hnot : y ∉ B) (ha : G.Adj x y) :
      y ∈ p.support := by
    by_cases hyA : y ∈ A
    · by_cases heq : y = v
      · exact heq ▸ p.start_mem_support
      · exact (hnot (hcl hx (Finset.mem_erase.mpr ⟨heq, hyA⟩) ha)).elim
    · exact hout (hBA hx) hy hyA ha
  by_cases hsmall : B.card ≤ 2 * b
  · refine ⟨B, hBA.trans hAR, hsize, hsmall, ?_⟩
    have hsub : boundary G R B ⊆ (Finset.range t).image p.getVert := by
      intro y hy
      obtain ⟨hyr, x, hx, ha⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, heq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
        (hBout hx (Finset.mem_sdiff.mp hyr).1 (Finset.mem_sdiff.mp hyr).2 ha)
      have hnear := near_stack ht hc hconn hp hv (hBA hx) havoid hi (heq.symm ▸ ha)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hnear, heq⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range t))
  · have hbconn := hchoice.resolve_left hsmall
    obtain ⟨w, hw, hwv⟩ := touches_tip hconn hv hB (Finset.card_pos.mp (by omega)) hcl
    have avoidB {z} (hz : z ∈ p.support) : z ∉ B := by
      intro hzB
      rcases p.mem_support_iff.mp hz with heq | htail
      · exact (Finset.mem_erase.mp (hB hzB)).1 heq
      · exact havoid _ htail (hBA hzB)
    have hp' : (p.cons hwv).IsPath :=
      (Walk.cons_isPath_iff ..).mpr ⟨hp, fun hm ↦ avoidB hm hw⟩
    exact search hb ht hc R B (hBA.trans hAR) (lt_of_not_ge hsmall) hbconn
      (p.cons hwv) hp' hw (fun _ hz ↦ avoidB (by simpa using hz))
      (fun _ _ hx hy hn ha ↦ by simpa using Or.inr (hBout hx hy hn ha))
termination_by A.card
decreasing_by exact (Finset.card_le_card hB).trans_lt (Finset.card_erase_lt_of_mem hv)

/-- A batch of at least `b` and at most `2 * b` vertices can be removed from any
current vertex set of order at least `b`, copying at most `t` of its other vertices. -/
theorem exists_batch (G : SimpleGraph V) {b t : ℕ} (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t)
    (R : Finset V) (hR : b ≤ R.card) :
    ∃ S ⊆ R, b ≤ S.card ∧ S.card ≤ 2 * b ∧ (boundary G R S).card ≤ t := by
  obtain ⟨A, hA, hsize, hcl, hchoice⟩ := closed_block G R hR
  by_cases hsmall : A.card ≤ 2 * b
  · refine ⟨A, hA, hsize, hsmall, ?_⟩
    have he : boundary G R A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyr, x, hx, ha⟩ := Finset.mem_filter.mp hy
      exact (Finset.mem_sdiff.mp hyr).2 (hcl hx (Finset.mem_sdiff.mp hyr).1 ha)
    simp [he]
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact search hb ht hc R A hA (lt_of_not_ge hsmall) (hchoice.resolve_left hsmall)
      (.nil : G.Walk v v) (by simp) hv (by simp)
      (fun _ _ hx hy hn ha ↦ (hn (hcl hx hy ha)).elim)

/-- Keep `U` as the vertex set, but only take edges incident to the assigned block `S`. -/
private def incidentPiece (G : SimpleGraph V) (U S : Finset V) : G.Subgraph where
  verts := U
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  adj_sub h := h.2.2.1
  edge_vert h := h.1
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

variable [Fintype V]

private theorem order_incidentPiece (U S : Finset V) :
    Fintype.card (incidentPiece G U S).verts = U.card := by
  rw [Set.fintypeCard_eq_ncard]
  exact Set.ncard_coe_finset U

/-- Induction invariant for an exact partition of the edges with both ends in `R`.
Using ambient subgraphs throughout avoids any relabeling when a piece is added. -/
private structure PackOn (G : SimpleGraph V) (R : Finset V) (b t : ℕ)
    (D : Finset G.Subgraph) : Prop where
  inside : ∀ H ∈ D, H.verts ⊆ (R : Set V)
  disj : (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet
  cover : ∀ ⦃x y⦄, x ∈ R → y ∈ R → G.Adj x y → ∃ H ∈ D, H.Adj x y
  small : ∀ H ∈ D, Fintype.card H.verts ≤ 2 * b + t
  total : b * (∑ H ∈ D, Fintype.card H.verts) ≤ (b + t) * R.card

private theorem pack_small (G : SimpleGraph V) (R : Finset V) (h : R.card ≤ 2 * b + t) :
    ∃ D, PackOn G R b t D := by
  let H := incidentPiece G R R
  have hord : Fintype.card H.verts = R.card := order_incidentPiece ..
  refine ⟨{H}, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain rfl := Finset.mem_singleton.mp hK
    exact Set.Subset.rfl
  · simpa only [Finset.coe_singleton] using Set.pairwiseDisjoint_singleton H Subgraph.edgeSet
  · intro x y hx hy ha
    exact ⟨H, Finset.mem_singleton_self _, hx, hy, ha, Or.inl hx⟩
  · intro K hK
    obtain rfl := Finset.mem_singleton.mp hK
    exact hord.le.trans h
  · simp only [Finset.sum_singleton, hord]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Pay for the copied boundary vertices using the `b` new vertices of the batch. -/
private theorem pack_insert {R S : Finset V} {D : Finset G.Subgraph}
    (hS : S ⊆ R) (hne : S.Nonempty) (hlo : b ≤ S.card) (hhi : S.card ≤ 2 * b)
    (ht : (boundary G R S).card ≤ t) (hD : PackOn G (R \ S) b t D) :
    ∃ D', PackOn G R b t D' := by
  classical
  let U := S ∪ boundary G R S
  let P := incidentPiece G U S
  have hsU : S ⊆ U := Finset.subset_union_left
  have hUR : U ⊆ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hS h
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have hnear {x y} (hx : x ∈ S) (hy : y ∈ R) (ha : G.Adj x y) : y ∈ U := by
    by_cases h : y ∈ S
    · exact hsU h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy, h⟩, x, hx, ha⟩)
  have hord : Fintype.card P.verts ≤ S.card + t :=
    (order_incidentPiece U S (G := G)).le.trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ht _))
  have hnew : P ∉ D := by
    obtain ⟨v, hv⟩ := hne
    intro hPD
    exact (Finset.mem_sdiff.mp (hD.inside P hPD (hsU hv))).2 hv
  refine ⟨insert P D, ?_, ?_, ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hm
    · exact hUR
    · exact fun _ hx ↦ (Finset.mem_sdiff.mp (hD.inside H hm hx)).1
  · rw [Finset.coe_insert]
    apply hD.disj.insert
    intro H hH _
    apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he he'
      have h : P.Adj x y := he
      have h' : H.Adj x y := he'
      rcases h.2.2.2 with hx | hy
      · exact (Finset.mem_sdiff.mp (hD.inside H hH (H.edge_vert h'))).2 hx
      · exact (Finset.mem_sdiff.mp (hD.inside H hH (H.edge_vert (H.adj_symm h')))).2 hy
  · intro x y hx hy ha
    by_cases h : x ∈ S
    · exact ⟨P, Finset.mem_insert_self .., hsU h, hnear h hy ha, ha, Or.inl h⟩
    by_cases h' : y ∈ S
    · exact ⟨P, Finset.mem_insert_self .., hnear h' hx ha.symm, hsU h', ha, Or.inr h'⟩
    obtain ⟨H, hH, hadj⟩ := hD.cover (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      (Finset.mem_sdiff.mpr ⟨hy, h'⟩) ha
    exact ⟨H, Finset.mem_insert_of_mem hH, hadj⟩
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hm
    · exact hord.trans (Nat.add_le_add_right hhi _)
    · exact hD.small H hm
  · have hpay : b * Fintype.card P.verts ≤ (b + t) * S.card := calc
      _ ≤ b * (S.card + t) := Nat.mul_le_mul_left _ hord
      _ = b * S.card + t * b := by rw [Nat.mul_add, Nat.mul_comm b t]
      _ ≤ b * S.card + t * S.card := Nat.add_le_add_left (Nat.mul_le_mul_left t hlo) _
      _ = _ := (Nat.add_mul ..).symm
    rw [Finset.sum_insert hnew, Nat.mul_add]
    simpa only [← Nat.mul_add, Nat.add_comm S.card (R \ S).card,
      Finset.card_sdiff_add_card_eq_card hS] using Nat.add_le_add hpay hD.total

private theorem pack (G : SimpleGraph V) (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t) (R : Finset V) :
    ∃ D, PackOn G R b t D := by
  classical
  by_cases h : R.card ≤ 2 * b + t
  · exact pack_small G R h
  obtain ⟨S, hS, hlo, hhi, hfr⟩ := exists_batch G hb ht hc R (by omega)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D, hD⟩ := pack G hb ht hc (R \ S)
  exact pack_insert hS hne hlo hhi hfr hD
termination_by R.card
decreasing_by exact Finset.card_lt_card (Finset.sdiff_ssubset hS hne)

end DFS184

/-- Bounded-circumference packing, with the pieces given as a finset.
`IsDecomposition` asserts both disjointness of edge sets and exact coverage. -/
theorem exists_dfs_packing_finset {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b t : ℕ} (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧
      (∀ H ∈ D, Fintype.card H.verts ≤ 2 * b + t) ∧
      b * (∑ H ∈ D, Fintype.card H.verts) ≤ (b + t) * Fintype.card V := by
  obtain ⟨D, hD⟩ := DFS184.pack G hb ht hc Finset.univ
  refine ⟨D, ⟨hD.disj, ?_⟩, hD.small, by simpa using hD.total⟩
  ext e
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨H, _, he⟩
    exact H.edgeSet_subset he
  · induction e using Sym2.ind with
    | h x y =>
      intro ha
      obtain ⟨H, hm, hadj⟩ := hD.cover (Finset.mem_univ x) (Finset.mem_univ y) ha
      exact ⟨H, hm, hadj⟩

/-- Indexed DFS packing lemma. The total order counts every copy of every vertex
in every piece. The displayed multiplicative inequality avoids any division. -/
theorem exists_dfs_packing {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b t : ℕ} (hb : 1 ≤ b) (ht : 2 ≤ t)
    (hc : ∀ a (p : G.Walk a a), p.IsCycle → p.length ≤ t) :
    ∃ (k : ℕ) (P : Fin k → G.Subgraph), IsDecomposition G (Finset.univ.image P) ∧
      (∀ i, Fintype.card (P i).verts ≤ 2 * b + t) ∧
      b * (∑ i, Fintype.card (P i).verts) ≤ (b + t) * Fintype.card V := by
  classical
  obtain ⟨D, hD, hsmall, htotal⟩ := exists_dfs_packing_finset G hb ht hc
  let e := D.equivFin.symm
  let P (i : Fin D.card) : G.Subgraph := e i
  have himage : Finset.univ.image P = D := by
    ext H
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (e i).prop
    · intro hH
      obtain ⟨i, hi⟩ := e.surjective ⟨H, hH⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  refine ⟨D.card, P, by rwa [himage], fun i ↦ hsmall _ (e i).prop, ?_⟩
  have hs : (∑ i, Fintype.card (P i).verts) = ∑ H ∈ D, Fintype.card H.verts :=
    (e.sum_comp (fun H : D ↦ Fintype.card H.val.verts)).trans
      (Finset.sum_coe_sort D (fun H : G.Subgraph ↦ Fintype.card H.verts))
  rwa [hs]


end EG184Work
