/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.LovaszPaths

/-!
# Veblen Cycle Decomposition Relative to an Acyclic Base

Proves that any even-degree graph `J ≤ A ⊔ B` with `A.IsAcyclic` decomposes into at most
`(J ⊓ B).edgeSet.ncard` edge-disjoint simple cycles (`0` single edges). In particular, the union
of two edge-disjoint `SimplePath`s sharing both endpoints (`P₁` from `u` to `v` and `P₂` from `v`
to `u`) decomposes into at most `P₂.walk.length` simple cycles.
-/

open SimpleGraph

namespace Erdos184Proof

private lemma consec_idx_diff_one {V : Type*} [DecidableEq V] {l : List V} (hnd : l.Nodup) {x y : V}
    (hmem : memConsecSym l s(x, y)) :
    l.idxOf x + 1 = l.idxOf y ∨ l.idxOf y + 1 = l.idxOf x := by
  induction l with
  | nil => simp [memConsecSym] at hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases t with _ | ⟨b, t'⟩
    · simp [memConsecSym] at hmem
    · simp only [memConsecSym] at hmem
      rcases hmem with heq | htail
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left
          have hne : x ≠ y := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne, List.idxOf_cons_self]
        · right
          have hne : y ≠ x := fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne, List.idxOf_cons_self]
      · have hxa : a ≠ x := fun h ↦ hnd.1 (h ▸ (mem_of_memConsecSym htail).1)
        have hya : a ≠ y := fun h ↦ hnd.1 (h ▸ (mem_of_memConsecSym htail).2)
        rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hya]
        rcases ih hnd.2 htail with h1 | h2
        · left; omega
        · right; omega

open scoped Classical in
/-- The spanning subgraph of any `SimplePath` is acyclic. -/
lemma simplePath_graph_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : SimplePath G) : P.graph.IsAcyclic := by
  intro u c hc
  let l := P.walk.support
  have hnd : l.Nodup := P.support_nodup
  let S : Finset V := c.support.toFinset
  have huS : u ∈ S := List.mem_toFinset.mpr c.start_mem_support
  obtain ⟨xmin, hxmin_S, hmin⟩ := S.exists_min_image (fun z ↦ l.idxOf z) ⟨u, huS⟩
  have hxmin_c : xmin ∈ c.support := List.mem_toFinset.mp hxmin_S
  let c' := c.rotate xmin hxmin_c
  have hc'_cyc : c'.IsCycle := hc.rotate hxmin_c
  have hc'_sub : ∀ {a b : V}, c'.toSubgraph.Adj a b → a ∈ S ∧ b ∈ S ∧ P.graph.Adj a b := by
    intro a b hab
    rw [Walk.adj_toSubgraph_iff_mem_edges] at hab
    obtain ⟨rot_n, hrot_edges⟩ := Walk.rotate_edges c xmin hxmin_c
    have hmem_c : s(a, b) ∈ c.edges := by
      rw [← hrot_edges, List.mem_rotate]
      exact hab
    have hsub_c := Walk.edges_subset_edgeSet c hmem_c
    rw [mem_edgeSet] at hsub_c
    have ha_c : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c hmem_c
    have hb_c : b ∈ c.support := Walk.snd_mem_support_of_mem_edges c hmem_c
    exact ⟨List.mem_toFinset.mpr ha_c, List.mem_toFinset.mpr hb_c, hsub_c⟩
  cases hrot : c' with
  | nil =>
    rw [hrot] at hc'_cyc
    exact Walk.not_isCycle_nil hc'_cyc
  | @cons _ y₁ _ hadj₁ q =>
    have hlen3 : 3 ≤ (Walk.cons hadj₁ q).length := by
      rw [← hrot]; exact hc'_cyc.three_le_length
    cases hq_rev : q.reverse with
    | nil =>
      have hl : q.reverse.length = 0 := by rw [hq_rev]; rfl
      rw [Walk.length_reverse] at hl
      simp [hl] at hlen3
    | @cons _ y₂ _ hadj₂ r_rev =>
      have hmem₁ : s(xmin, y₁) ∈ (Walk.cons hadj₁ q).edges := by simp
      have hmem₂ : s(xmin, y₂) ∈ q.edges := by
        have h1 : s(xmin, y₂) ∈ q.reverse.edges := by rw [hq_rev]; simp
        rwa [Walk.edges_reverse, List.mem_reverse] at h1
      have hy₁_ne_y₂ : y₁ ≠ y₂ := by
        intro hEq
        have hnd_e : (Walk.cons hadj₁ q).edges.Nodup := by
          rw [← hrot]; exact hc'_cyc.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd_e
        exact hnd_e.1 (hEq ▸ hmem₂)
      have hy₁_S : y₁ ∈ S := by
        have h : c'.toSubgraph.Adj xmin y₁ := by
          rw [Walk.adj_toSubgraph_iff_mem_edges, hrot]; exact hmem₁
        exact (hc'_sub h).2.1
      have hy₂_S : y₂ ∈ S := by
        have h : c'.toSubgraph.Adj xmin y₂ := by
          rw [Walk.adj_toSubgraph_iff_mem_edges, hrot, Walk.edges_cons]
          exact List.mem_cons_of_mem _ hmem₂
        exact (hc'_sub h).2.1
      have hc₁ := consec_idx_diff_one hnd ((simplePath_graph_adj_iff_memConsecSym P xmin y₁).mp hadj₁)
      have hc₂ := consec_idx_diff_one hnd ((simplePath_graph_adj_iff_memConsecSym P xmin y₂).mp hadj₂)
      have hm₁ : l.idxOf xmin ≤ l.idxOf y₁ := hmin y₁ hy₁_S
      have hm₂ : l.idxOf xmin ≤ l.idxOf y₂ := hmin y₂ hy₂_S
      have hidx_eq : l.idxOf y₁ = l.idxOf y₂ := by omega
      have hy₁_l : y₁ ∈ l := (P.adj_imp_mem_support hadj₁).2
      exact hy₁_ne_y₂ ((List.idxOf_inj hy₁_l).mp hidx_eq)

open scoped Classical in
private lemma ncard_neighborSet_eq_deg_vb {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V)
    {inst : Fintype (H.neighborSet v)} :
    (H.neighborSet v).ncard = @SimpleGraph.degree V H v inst := by
  rw [Set.ncard_eq_toFinset_card']
  have heq : (H.neighborSet v).toFinset = @SimpleGraph.neighborFinset V H v inst := by
    ext w
    simp [mem_neighborFinset]
  rw [heq, card_neighborFinset_eq_degree]

private lemma ncard_neighborSet_sup_disj {V : Type*} [Finite V] {A B : SimpleGraph V}
    (hd : Disjoint A B) (v : V) :
    ((A ⊔ B).neighborSet v).ncard = (A.neighborSet v).ncard + (B.neighborSet v).ncard := by
  have hset : (A ⊔ B).neighborSet v = A.neighborSet v ∪ B.neighborSet v := by
    ext w; simp [neighborSet]
  have hdisj : Disjoint (A.neighborSet v) (B.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w hwA hwB
    exact disjoint_iff_inf_le.mp hd ⟨hwA, hwB⟩
  rw [hset, Set.ncard_union_eq hdisj]

private lemma ncard_neighborSet_sdiff_add {V : Type*} [Finite V] {J C : SimpleGraph V}
    (hle : C ≤ J) (v : V) :
    ((J \ C).neighborSet v).ncard + (C.neighborSet v).ncard = (J.neighborSet v).ncard := by
  have hd : Disjoint (J \ C) C := disjoint_sdiff_self_left
  have hsup : (J \ C) ⊔ C = J := sdiff_sup_cancel hle
  have h := ncard_neighborSet_sup_disj hd v
  rwa [hsup, eq_comm] at h

open scoped Classical in
/-- Every simple cycle subgraph `c.toSubgraph.spanningCoe` (`c.IsCycle`) has even degree at every
vertex (`0` or `2`). -/
lemma walk_isCycle_even_ncard {V : Type*} [Fintype V] {J : SimpleGraph V}
    {u : V} {c : J.Walk u u} (hc : c.IsCycle) (v : V) :
    Even ((c.toSubgraph.spanningCoe.neighborSet v).ncard) := by
  cases c with
  | nil => exact False.elim (Walk.not_isCycle_nil hc)
  | @cons _ w _ hadj p =>
    have hp_path : p.IsPath := Walk.IsPath.mk' hc.support_nodup
    have hwu : w ≠ u := hadj.ne.symm
    let P : SimplePath J := ⟨w, u, hwu, p, hp_path⟩
    let E1 := (Walk.cons hadj Walk.nil).toSubgraph.spanningCoe
    have hdisj : Disjoint E1 P.graph := by
      rw [disjoint_iff_inf_le]
      intro a b ⟨h1, h2⟩
      rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges] at h1
      change P.graph.Adj a b at h2
      rw [SimplePath.graph_adj_iff_mem_edges] at h2
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at h1
      have hnd := hc.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 (h1 ▸ h2)
    have hsup : (Walk.cons hadj p).toSubgraph.spanningCoe = E1 ⊔ P.graph := by
      ext a b
      simp [E1, P, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges,
        SimplePath.graph_adj_iff_mem_edges]
    rw [hsup, ncard_neighborSet_sup_disj hdisj v]
    have hE1_odd : Odd ((E1.neighborSet v).ncard) ↔ v = u ∨ v = w := by
      have hadj_E1 : ∀ a b : V, E1.Adj a b ↔ (a = u ∧ b = w) ∨ (a = w ∧ b = u) := by
        intro a b
        rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]
        simp
      by_cases hv : v = u ∨ v = w
      · simp only [hv, iff_true]
        rcases hv with rfl | rfl
        · have heq : E1.neighborSet v = {w} := by
            ext t
            change E1.Adj v t ↔ t = w
            rw [hadj_E1]
            exact ⟨fun h ↦ h.elim (·.2) (fun h2 ↦ False.elim (hadj.ne h2.1)),
              fun h ↦ h ▸ Or.inl ⟨rfl, rfl⟩⟩
          rw [heq, Set.ncard_singleton]; exact odd_one
        · have heq : E1.neighborSet v = {u} := by
            ext t
            change E1.Adj v t ↔ t = u
            rw [hadj_E1]
            exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (hadj.ne.symm h1.1)) (·.2),
              fun h ↦ h ▸ Or.inr ⟨rfl, rfl⟩⟩
          rw [heq, Set.ncard_singleton]; exact odd_one
      · simp only [hv, iff_false, Nat.not_odd_iff_even]
        push Not at hv
        have heq : E1.neighborSet v = ∅ := by
          ext t; simp [neighborSet, hadj_E1, hv.1, hv.2]
        rw [heq, Set.ncard_empty]; exact Even.zero
    have hP_odd : Odd ((P.graph.neighborSet v).ncard) ↔ v = u ∨ v = w := by
      rw [ncard_neighborSet_eq_deg_vb P.graph v, simplePath_degree_parity P v]
      dsimp [P]
      exact or_comm
    by_cases hv : v = u ∨ v = w
    · exact (hE1_odd.mpr hv).add_odd (hP_odd.mpr hv)
    · have heE : Even ((E1.neighborSet v).ncard) := Nat.not_odd_iff_even.mp (mt hE1_odd.mp hv)
      have heP : Even ((P.graph.neighborSet v).ncard) := Nat.not_odd_iff_even.mp (mt hP_odd.mp hv)
      exact heE.add heP

open scoped Classical in
/-- **Veblen Cycle Decomposition Relative to an Acyclic Base**:
If `J ≤ A ⊔ B` with `A.IsAcyclic` and every vertex has even degree in `J`, then `J` decomposes into
at most `(J ⊓ B).edgeSet.ncard` edge-disjoint simple cycles. -/
theorem veblen_decomp_le_sup_acyclic {V : Type*} [Fintype V]
    {J A B : SimpleGraph V} (hacyc : A.IsAcyclic) (hle : J ≤ A ⊔ B)
    (heven : ∀ v : V, Even ((J.neighborSet v).ncard)) :
    HasCycleEdgeDecomp J (J ⊓ B).edgeSet.ncard := by
  suffices ∀ (m : ℕ) (J : SimpleGraph V),
      J ≤ A ⊔ B → (∀ v : V, Even ((J.neighborSet v).ncard)) →
      (J ⊓ B).edgeSet.ncard ≤ m →
      HasCycleEdgeDecomp J m by
    exact this _ J hle heven le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J hJ_le hJ_even hm
    by_cases hJ_bot : J = ⊥
    · subst hJ_bot
      exact HasCycleEdgeDecomp.bot.mono (Nat.zero_le m)
    · have hnot_acyc : ¬ J.IsAcyclic := by
        intro ha
        apply hJ_bot
        apply isAcyclic_eq_bot_of_all_even_degree ha
        intro v
        rw [← ncard_neighborSet_eq_deg_vb J v]
        exact hJ_even v
      unfold SimpleGraph.IsAcyclic at hnot_acyc
      push Not at hnot_acyc
      obtain ⟨u, c, hc_cyc⟩ := hnot_acyc
      let C := c.toSubgraph.spanningCoe
      have hCJ : C ≤ J := fun _ _ h ↦ c.toSubgraph.adj_sub h
      have hnot_CA : ¬ C ≤ A := by
        intro hCA
        have hc_in_A : ∀ e ∈ c.edges, e ∈ A.edgeSet := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            rw [mem_edgeSet]
            apply hCA
            rw [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges]
            exact he
        exact hacyc (c.transfer A hc_in_A) (hc_cyc.transfer hc_in_A)
      have hex_edge : ∃ x y : V, C.Adj x y ∧ ¬ A.Adj x y := by
        by_contra hall
        push Not at hall
        exact hnot_CA fun x y hxy ↦ hall x y hxy
      obtain ⟨x₀, y₀, hx₀y₀_C, hnot_A⟩ := hex_edge
      have hx₀y₀_J : J.Adj x₀ y₀ := hCJ hx₀y₀_C
      have hx₀y₀_B : B.Adj x₀ y₀ := by
        rcases hJ_le hx₀y₀_J with hA | hB
        · exact False.elim (hnot_A hA)
        · exact hB
      let J' := J \ C
      have hJ'_le : J' ≤ A ⊔ B := sdiff_le.trans hJ_le
      have hJ'_even : ∀ v : V, Even ((J'.neighborSet v).ncard) := by
        intro v
        have hsum : (J'.neighborSet v).ncard + (C.neighborSet v).ncard =
            (J.neighborSet v).ncard := ncard_neighborSet_sdiff_add hCJ v
        obtain ⟨k₁, hk₁⟩ := walk_isCycle_even_ncard hc_cyc v
        obtain ⟨k₂, hk₂⟩ := hJ_even v
        rw [hk₁, hk₂] at hsum
        refine ⟨k₂ - k₁, ?_⟩
        omega
      have hssub : (J' ⊓ B).edgeSet ⊂ (J ⊓ B).edgeSet := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ ?_, fun hEq ↦ ?_⟩
        · exact Sym2.ind (fun a b ⟨⟨hJ, _⟩, hB⟩ ↦ ⟨hJ, hB⟩) e he
        · have hin : s(x₀, y₀) ∈ (J ⊓ B).edgeSet := ⟨hx₀y₀_J, hx₀y₀_B⟩
          rw [← hEq] at hin
          exact hin.1.2 hx₀y₀_C
      have hlt : (J' ⊓ B).edgeSet.ncard < m :=
        (Set.ncard_lt_ncard hssub (Set.toFinite _)).trans_le hm
      have hih := ih (J' ⊓ B).edgeSet.ncard hlt J' hJ'_le hJ'_even le_rfl
      exact (HasCycleEdgeDecomp.peel_cycle hc_cyc hih).mono (by omega)

open scoped Classical in
/-- Two edge-disjoint `SimplePath`s `P₁` and `P₂` with the same unordered pair of endpoints
(`{P₁.u, P₁.v} = {P₂.u, P₂.v}`) have `HasCycleEdgeDecomp (P₁.graph ⊔ P₂.graph) P₂.walk.length`. -/
theorem two_paths_same_ends_decomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P₁ P₂ : SimplePath G)
    (hdisj : Disjoint P₁.graph P₂.graph)
    (hends : (P₁.u = P₂.u ∧ P₁.v = P₂.v) ∨ (P₁.u = P₂.v ∧ P₁.v = P₂.u)) :
    HasCycleEdgeDecomp (P₁.graph ⊔ P₂.graph) P₂.walk.length := by
  let J := P₁.graph ⊔ P₂.graph
  have heven : ∀ v : V, Even ((J.neighborSet v).ncard) := by
    intro v
    rw [ncard_neighborSet_sup_disj hdisj v]
    have h1 : Odd ((P₁.graph.neighborSet v).ncard) ↔ v = P₁.u ∨ v = P₁.v := by
      rw [ncard_neighborSet_eq_deg_vb P₁.graph v, simplePath_degree_parity P₁ v]
    have h2 : Odd ((P₂.graph.neighborSet v).ncard) ↔ v = P₁.u ∨ v = P₁.v := by
      rw [ncard_neighborSet_eq_deg_vb P₂.graph v, simplePath_degree_parity P₂ v]
      rcases hends with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
      · rw [hu, hv, or_comm]
    by_cases hv : v = P₁.u ∨ v = P₁.v
    · exact (h1.mpr hv).add_odd (h2.mpr hv)
    · have he1 : Even ((P₁.graph.neighborSet v).ncard) := Nat.not_odd_iff_even.mp (mt h1.mp hv)
      have he2 : Even ((P₂.graph.neighborSet v).ncard) := Nat.not_odd_iff_even.mp (mt h2.mp hv)
      exact he1.add he2
  have hdec := veblen_decomp_le_sup_acyclic (simplePath_graph_isAcyclic P₁)
    (le_rfl : J ≤ P₁.graph ⊔ P₂.graph) heven
  refine hdec.mono ?_
  have hsub : (J ⊓ P₂.graph).edgeSet ⊆ (P₂.walk.edges.toFinset : Set (Sym2 V)) := by
    intro e he
    rw [Finset.mem_coe, List.mem_toFinset]
    refine Sym2.ind (fun a b ⟨_, hP₂⟩ ↦ ?_) e he
    exact (SimplePath.graph_adj_iff_mem_edges P₂ a b).mp hP₂
  calc
    (J ⊓ P₂.graph).edgeSet.ncard
      ≤ (P₂.walk.edges.toFinset : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub
    _ = P₂.walk.edges.toFinset.card := Set.ncard_coe_finset _
    _ ≤ P₂.walk.edges.length := List.toFinset_card_le _
    _ = P₂.walk.length := P₂.walk.length_edges

end Erdos184Proof
