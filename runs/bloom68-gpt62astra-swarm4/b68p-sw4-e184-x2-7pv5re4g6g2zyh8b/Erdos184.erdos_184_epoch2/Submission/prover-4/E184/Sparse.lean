import Submission.E184.PlanDef

/-! # A sparse split on a finite vertex domain

Work in the vertex type `U` when peeling and separating, so the scales depend on
`U.card` even when the ambient type is infinite. Push the peeled cycles and the
components of the separator complement back to the ambient type by embeddings.
-/

namespace Erdos184.EG

open SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

namespace SparseStep

private abbrev incl (U : Finset V) : U ↪ V := Function.Embedding.subtype _

private abbrev graphOn (E : ESet V) (U : Finset V) : SimpleGraph U :=
  (fromEdgeSet (E : Set (Sym2 V))).induce (U : Set V)

/-- Restricting to `U` loses no edge, and deleting loops in `fromEdgeSet` loses
none either, thanks to `On`. -/
private lemma domain_edges {E : ESet V} {U : Finset V} (hEU : On E U) :
    (graphOn E U).edgeFinset.map (incl U).sym2Map = E := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp he
    induction z using Sym2.ind with | _ x y =>
    exact (show (fromEdgeSet (E : Set (Sym2 V))).Adj x.val y.val from mem_edgeFinset.mp hz).1
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    obtain ⟨hdiag, hends⟩ := hEU _ he
    let u : U := ⟨x, hends _ (Sym2.mem_mk_left ..)⟩
    let v : U := ⟨y, hends _ (Sym2.mem_mk_right ..)⟩
    refine Finset.mem_map.mpr ⟨s(u,v), mem_edgeFinset.mpr ?_, rfl⟩
    exact ⟨he, fun h ↦ hdiag (Sym2.mk_isDiag_iff.mpr h)⟩

/-- A core in the subtype graph would give a forbidden ambient finset: every
neighbor in the core embeds in the required filter. -/
private lemma no_core {E : ESet V} {U : Finset V} {d : ℕ}
    (hno : ¬ ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ U ∧
      ∀ v ∈ Q, d ≤ (Q.filter fun w => s(v,w) ∈ E).card) :
    ¬ Scales.HasDegreeCore (graphOn E U) d := by
  classical
  rintro ⟨S, ⟨u, hu⟩, hdeg⟩
  let Q := S.toFinset.map (incl U)
  have memQ (z : S) : z.val.val ∈ Q :=
    Finset.mem_map.mpr ⟨z.val, Set.mem_toFinset.mpr z.property, rfl⟩
  apply hno
  refine ⟨Q, ⟨_, memQ ⟨u, hu⟩⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    let z : S := ⟨v, Set.mem_toFinset.mp hv⟩
    apply (hdeg z).trans
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w : S ↦ w.val.val) (fun w hw ↦ ?_)
      (Subtype.val_injective.comp Subtype.val_injective).injOn
    have ha : (fromEdgeSet (E : Set (Sym2 V))).Adj z.val.val w.val.val :=
      (((graphOn E U).induce S).mem_neighborFinset z w).mp hw
    exact Finset.mem_filter.mpr ⟨memQ w, ha.1⟩

private lemma pathEdges_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    pathEdges p.support = p.edges.toFinset := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.support_cons, Walk.edges_cons, List.toFinset_cons, ← ih]
    rw [← q.cons_tail_support]
    rfl

private lemma isPiece_edges_of_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : IsPiece p.edges.toFinset := by
  have hclose : p.support.dropLast ++ [v] = p.support := by
    simpa only [Walk.getLast_support] using List.dropLast_concat_getLast p.support_ne_nil
  have hlen : p.support.dropLast.length = p.length := by simp
  refine Or.inr ⟨p.support.dropLast, hp.nodup_dropLast_support, hlen ▸ hp.three_le_length, ?_⟩
  cases he : p.support.dropLast with
  | nil =>
    have h := hp.three_le_length
    simp [he] at hlen
    omega
  | cons a l =>
    rw [he] at hclose
    have ha : a = v := by
      rw [← p.cons_tail_support] at hclose
      exact (List.cons.inj hclose).1
    subst a
    rw [← pathEdges_support, ← hclose]
    rfl

/-- The image of the peeled union is a sub-finset of `E` of cost at most one
per peeled cycle. Injectivity preserves both simplicity and edge-disjointness. -/
private lemma peeled_packing {E : ESet V} {U : Finset V} (hEU : On E U)
    {L : ℕ} {D : Finset (ESet U)} (hD : Scales.CyclePeeling (graphOn E U) L D) :
    let paid := (D.biUnion id).map (incl U).sym2Map
    paid ⊆ E ∧ Cost paid D.card := by
  classical
  let emb := (incl U).sym2Map
  constructor
  · rw [← domain_edges hEU]
    apply Finset.map_subset_map.mpr
    intro e he
    obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_, p, _, _, rfl⟩ := hD.long d hd
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp hmem))
  · have disj : (D : Set (ESet U)).PairwiseDisjoint (fun d ↦ d.map emb) :=
      fun _ hi _ hj hij ↦ (Finset.disjoint_map emb).mpr (hD.disj hi hj hij)
    have piece (d : ESet U) (hd : d ∈ D) : Cost (d.map emb) 1 := by
      obtain ⟨_, p, hp, _, rfl⟩ := hD.long d hd
      let f : graphOn E U ↪g fromEdgeSet (E : Set (Sym2 V)) := Embedding.induce (U : Set V)
      have hmap : p.edges.toFinset.map emb = (p.map f.toHom).edges.toFinset := by
        ext e
        rw [Walk.edges_map]
        simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]
        rfl
      rw [hmap]
      exact Cost.piece (isPiece_edges_of_cycle (hp.map f.injective))
    simpa only [emb, Finset.map_eq_image, Finset.biUnion_image, id_eq, ← Finset.card_eq_sum_ones]
      using Cost.biUnion D (fun d ↦ d.map emb) (fun _ ↦ 1) disj piece

/-- Represent the actual components outside `R` by disjoint finsets in `V`.
Every surviving adjacency puts both its endpoints in one such finset. -/
private lemma component_parts {U : Finset V} (G : SimpleGraph U) (R : Finset U)
    (hbal : ∀ C : (G.induce (R : Set U)ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ U.card) :
    ∃ B : Finset (Finset V), (B : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ b ∈ B, b ⊆ U \ R.map (incl U)) ∧ (∀ b ∈ B, 2 * b.card ≤ U.card) ∧
      ∀ x y : U, x ∉ R → y ∉ R → G.Adj x y → ∃ b ∈ B, x.val ∈ b ∧ y.val ∈ b := by
  classical
  let W : Set U := (R : Set U)ᶜ
  let H := G.induce W
  let f : W ↪ V := (Function.Embedding.subtype _).trans (incl U)
  let block (C : H.ConnectedComponent) := C.supp.toFinset.map f
  let := Fintype.ofFinite H.ConnectedComponent
  let B := Finset.univ.image block
  have memB {b : Finset V} : b ∈ B ↔ ∃ C, block C = b := by simp [B]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro b hb c hc hbc
    obtain ⟨C, rfl⟩ := memB.mp hb
    obtain ⟨D, rfl⟩ := memB.mp hc
    apply (Finset.disjoint_map f).mpr
    refine Finset.disjoint_left.mpr fun z hz hz' ↦ hbc (congrArg block ?_)
    have hc := (C.mem_supp_iff z).mp (Set.mem_toFinset.mp hz)
    have hd := (D.mem_supp_iff z).mp (Set.mem_toFinset.mp hz')
    exact hc.symm.trans hd
  · intro b hb x hx
    obtain ⟨C, rfl⟩ := memB.mp hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_sdiff.mpr ⟨z.val.property, fun h ↦ z.property ((Finset.mem_map' (incl U)).mp h)⟩
  · intro b hb
    obtain ⟨C, rfl⟩ := memB.mp hb
    simpa only [block, Finset.card_map, ← Set.ncard_eq_toFinset_card'] using hbal C
  · intro x y hx hy ha
    let a : W := ⟨x, hx⟩
    let b : W := ⟨y, hy⟩
    have hab : H.Adj a b := ha
    let C := H.connectedComponentMk a
    refine ⟨block C, memB.mpr ⟨C, rfl⟩, Finset.mem_map.mpr ⟨a, Set.mem_toFinset.mpr rfl, rfl⟩,
      Finset.mem_map.mpr ⟨b, Set.mem_toFinset.mpr ?_, rfl⟩⟩
    exact ConnectedComponent.sound hab.symm.reachable

open Scales in
private lemma twice_separator_le {t r : ℕ} (ht : cutoff ≤ t) (hr : r ≤ cycleL t + 1) :
    2 * (r : ℝ) ≤ (t : ℝ) / ((l t : ℝ) + 1)^2 := by
  apply (le_div_iff₀ (by positivity)).2
  suffices 2 * r * (l t + 1)^2 ≤ t by exact_mod_cast this
  have hL := cycleL_pos t
  have hj := eight_le_j ht
  calc
    _ ≤ (4 * cycleL t) * (l t + 1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = cycleL t * (4 * (l t + 1)^2) := by ring
    _ ≤ cycleL t * 2^(4 * j t) := Nat.mul_le_mul_left _ (four_mul_sq_le_pow (by omega))
    _ ≤ t := cycleL_mul_four_le ht

end SparseStep

open SparseStep

/-- A finite loopless domain with no induced minimum-degree core admits the
sparse recursive split, with independent square-log bounds for the peeling
charge and twice the size of the separator. -/
theorem exists_sparseOut (E : ESet V) (U : Finset V) (hEU : On E U)
    (ht : Scales.cutoff ≤ U.card)
    (hno : ¬ ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ U ∧
      ∀ v ∈ Q, Scales.delta U.card ≤ (Q.filter fun w => s(v,w) ∈ E).card) :
    Nonempty (SparseOut E U) := by
  classical
  let G := graphOn E U
  have hn : ¬ Scales.HasDegreeCore G (Scales.delta (Fintype.card U)) := by
    simpa only [Fintype.card_coe] using no_core hno
  obtain ⟨D, R, hD, _, hR, hDR, hbal⟩ :=
    Scales.exists_sparse_split G (by simpa only [Fintype.card_coe] using ht) hn
  simp only [Fintype.card_coe] at hD hR hDR hbal
  let paid := (D.biUnion id).map (incl U).sym2Map
  obtain ⟨hsub, hcost⟩ := peeled_packing hEU hD
  obtain ⟨B, hdisj, hparts, hhalf, hedge⟩ := component_parts (Scales.remainder G D) R hbal
  refine ⟨{
    parts := B
    sep := R.map (incl U)
    paid := paid
    charge := D.card
    parts_disj := hdisj
    sep_sub := ?_
    parts_sub := hparts
    half := hhalf
    paid_sub := hsub
    cost := hcost
    bill := ?_
    sep_bill := ?_
    cover := ?_ }⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  · have h : D.card ≤ U.card / (Scales.l U.card + 1)^2 := (Nat.le_add_right ..).trans hDR
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp h
  · rw [Finset.card_map]
    exact twice_separator_le ht hR
  · intro e he hsep
    obtain ⟨heE, hpaid⟩ := Finset.mem_sdiff.mp he
    rw [← domain_edges hEU] at heE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp heE
    induction z using Sym2.ind with | _ x y =>
    have hx : x ∉ R := fun h ↦ hsep ⟨x.val, Sym2.mem_mk_left .., Finset.mem_map_of_mem _ h⟩
    have hy : y ∉ R := fun h ↦ hsep ⟨y.val, Sym2.mem_mk_right .., Finset.mem_map_of_mem _ h⟩
    have ha : (Scales.remainder G D).Adj x y := deleteEdges_adj.mpr
      ⟨mem_edgeFinset.mp hz, fun h ↦ hpaid (Finset.mem_map_of_mem _ h)⟩
    obtain ⟨p, hp, hxp, hyp⟩ := hedge x y hx hy ha
    exact ⟨p, hp, mem_within.mpr ⟨he, Sym2.ball.mpr ⟨hxp, hyp⟩⟩⟩

end Erdos184.EG
