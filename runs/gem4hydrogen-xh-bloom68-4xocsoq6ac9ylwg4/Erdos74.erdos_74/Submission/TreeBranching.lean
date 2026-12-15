import Submission.Compactness

/-!
# Cycle-Hitting Tree Branching and Minimal Counterexample

This file defines the class `InClassF` of finite non-3-colorable graphs having bounded hitting
sets for all short odd cycles at every scale `L t`, proves that any finite graph inheriting the
`f`-subgraph-bipartiteness bound lies in `InClassF` (the Tree-Branching Lemma), and extracts a
minimal counterexample `(b_*, N_*, H)` in `InClassF`, proving `2 ≤ b_*` and `H.Connected`.
-/

open SimpleGraph

namespace Erdos74Disproof

/-- `InClassF H` holds when `H : SimpleGraph (Fin N)` is non-3-colorable and for every scale
`t : ℕ`, there is an edge set `T` of size `≤ t` hitting all odd cycles of length `≤ L t`. -/
def InClassF {N : ℕ} (H : SimpleGraph (Fin N)) : Prop :=
  ¬ H.Colorable 3 ∧
  ∀ t : ℕ, ∃ T : Finset (Sym2 (Fin N)),
    (T : Set (Sym2 (Fin N))) ⊆ H.edgeSet ∧ T.card ≤ t ∧
      NoShortOddCycles (H.deleteEdges (T : Set (Sym2 (Fin N)))) (L t)

/- Helper lemmas for `Finset.sup` of `Subgraph`s -/

private lemma le_finset_sup_subgraph {α V : Type*} {G : SimpleGraph V}
    [DecidableEq α] (s : Finset α) (g : α → G.Subgraph) {x : α} (hx : x ∈ s) :
    g x ≤ s.sup g :=
  Finset.le_sup hx

private lemma verts_finset_sup_subgraph_finite {α V : Type*} {G : SimpleGraph V}
    [DecidableEq α] (s : Finset α) (g : α → G.Subgraph)
    (hfin : ∀ x ∈ s, (g x).verts.Finite) :
    (s.sup g).verts.Finite := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Subgraph.verts_sup]
    exact Set.Finite.union (hfin a (Finset.mem_insert_self a s))
      (ih (fun x hx => hfin x (Finset.mem_insert_of_mem hx)))

private lemma verts_finset_sup_subgraph_ncard_le {α V : Type*} {G : SimpleGraph V}
    [DecidableEq α] (s : Finset α) (g : α → G.Subgraph)
    (hfin : ∀ x ∈ s, (g x).verts.Finite) :
    (s.sup g).verts.ncard ≤ ∑ x ∈ s, (g x).verts.ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Subgraph.verts_sup, Finset.sum_insert ha]
    have hfa : (g a).verts.Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (s.sup g).verts.Finite :=
      verts_finset_sup_subgraph_finite s g (fun x hx => hfin x (Finset.mem_insert_of_mem hx))
    have h1 : ((g a).verts ∪ (s.sup g).verts).ncard ≤
        (g a).verts.ncard + (s.sup g).verts.ncard := Set.ncard_union_le _ _
    have h2 := ih (fun x hx => hfin x (Finset.mem_insert_of_mem hx))
    omega

private lemma disjoint_edgeSet_finset_sup_subgraph {α V : Type*} {G : SimpleGraph V}
    [DecidableEq α] (s : Finset α) (g : α → G.Subgraph) (T : Set (Sym2 V))
    (hdisj : ∀ x ∈ s, Disjoint T (g x).edgeSet) :
    Disjoint T (s.sup g).edgeSet := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Subgraph.edgeSet_sup, Set.disjoint_union_right]
    exact ⟨hdisj a (Finset.mem_insert_self a s),
      ih (fun x hx => hdisj x (Finset.mem_insert_of_mem hx))⟩

/-- Subgraph of `H` formed by the vertices and edges of a cycle `c` in `H.deleteEdges T`. -/
private def cycleSubgraph {N : ℕ} (H : SimpleGraph (Fin N)) (T : Set (Sym2 (Fin N)))
    {a : Fin N} (c : (H.deleteEdges T).Walk a a) : H.Subgraph where
  verts := {v | v ∈ c.support}
  Adj u v := s(u, v) ∈ c.edges
  adj_sub h := by
    have hadj := c.adj_of_mem_edges h
    exact (deleteEdges_adj.mp hadj).1
  edge_vert h := c.fst_mem_support_of_mem_edges h
  symm := ⟨fun u v h => by simpa [Sym2.eq_swap] using h⟩

private lemma cycleSubgraph_verts_ncard_le {N : ℕ} (H : SimpleGraph (Fin N))
    (T : Set (Sym2 (Fin N))) {a : Fin N} (c : (H.deleteEdges T).Walk a a) (hc : c.IsCycle) :
    (cycleSubgraph H T c).verts.ncard ≤ c.length := by
  classical
  have hsub : (cycleSubgraph H T c).verts ⊆ (c.support.tail.toFinset : Set (Fin N)) := by
    intro v hv
    simp only [cycleSubgraph, Set.mem_ofPred_eq] at hv
    simp only [Finset.mem_coe, List.mem_toFinset]
    have hcons : c.support = a :: c.support.tail := by
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons _ _ => rfl
    rw [hcons, List.mem_cons] at hv
    rcases hv with rfl | htail
    · exact c.end_mem_tail_support hc.not_nil
    · exact htail
  have hle : (cycleSubgraph H T c).verts.ncard ≤ (c.support.tail.toFinset : Set (Fin N)).ncard :=
    Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hcard : c.support.tail.toFinset.card ≤ c.support.tail.length := List.toFinset_card_le _
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support, Nat.add_sub_cancel]
  omega

private lemma cycleSubgraph_disjoint {N : ℕ} (H : SimpleGraph (Fin N))
    (T : Set (Sym2 (Fin N))) {a : Fin N} (c : (H.deleteEdges T).Walk a a) :
    Disjoint T (cycleSubgraph H T c).edgeSet := by
  rw [Set.disjoint_left]
  intro e heT heC
  induction e using Sym2.ind with | _ u v =>
  have he' : s(u, v) ∈ c.edges := heC
  have hadj := c.adj_of_mem_edges he'
  rw [deleteEdges_adj] at hadj
  exact hadj.2 heT

private lemma cycleSubgraph_not_bipartite_of_disjoint {N : ℕ} {H : SimpleGraph (Fin N)}
    {T : Set (Sym2 (Fin N))} {a : Fin N} {c : (H.deleteEdges T).Walk a a}
    (hodd : Odd c.length) {A : H.Subgraph} (hCA : cycleSubgraph H T c ≤ A)
    {E : Set (Sym2 (Fin N))} (hb : (A.deleteEdges E).coe.IsBipartite) :
    (E ∩ (cycleSubgraph H T c).edgeSet).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hdisj : ∀ e ∈ c.edges, e ∉ E := by
    intro e he heE
    have heC : e ∈ (cycleSubgraph H T c).edgeSet := by
      induction e using Sym2.ind with | _ u v =>
      exact he
    have : e ∈ E ∩ (cycleSubgraph H T c).edgeSet := ⟨heE, heC⟩
    rw [hempty] at this
    exact this
  have hsuppA : ∀ x ∈ c.support, x ∈ A.verts := fun x hx => hCA.1 hx
  have hwalk : ∀ {u v : Fin N} (w : (H.deleteEdges T).Walk u v)
      (hsupp : ∀ x ∈ w.support, x ∈ A.verts),
      (∀ e ∈ w.edges, e ∈ (cycleSubgraph H T c).edgeSet) →
      (∀ e ∈ w.edges, e ∉ E) →
      ∃ w' : (A.deleteEdges E).coe.Walk
        ⟨u, hsupp u (Walk.start_mem_support _)⟩ ⟨v, hsupp v (Walk.end_mem_support _)⟩,
        w'.length = w.length := by
    intro u v w
    induction w with
    | nil =>
      intro hsupp _ _
      exact ⟨Walk.nil, rfl⟩
    | @cons u x v hadj q ih =>
      intro hsupp hCE hnE
      have huA : u ∈ (A.deleteEdges E).verts := hsupp u (Walk.start_mem_support _)
      have hxA : x ∈ (A.deleteEdges E).verts := hsupp x (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hsub : ∀ y ∈ q.support, y ∈ A.verts := fun y hy =>
        hsupp y (List.mem_cons_of_mem _ hy)
      have hCEq : ∀ e ∈ q.edges, e ∈ (cycleSubgraph H T c).edgeSet := fun e he =>
        hCE e (List.mem_cons_of_mem _ he)
      have hnEq : ∀ e ∈ q.edges, e ∉ E := fun e he => hnE e (List.mem_cons_of_mem _ he)
      obtain ⟨q', hq'⟩ := ih hsub hCEq hnEq
      have hadjCA : (cycleSubgraph H T c).Adj u x := hCE s(u, x) (List.mem_cons_self)
      have hadjA : A.Adj u x := hCA.2 hadjCA
      have hnEux : s(u, x) ∉ E := hnE s(u, x) (List.mem_cons_self)
      have hadj' : (A.deleteEdges E).coe.Adj ⟨u, huA⟩ ⟨x, hxA⟩ := ⟨hadjA, hnEux⟩
      refine ⟨Walk.cons hadj' q', ?_⟩
      rw [Walk.length_cons, hq', Walk.length_cons]
  have hCEself : ∀ e ∈ c.edges, e ∈ (cycleSubgraph H T c).edgeSet := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    exact he
  obtain ⟨c', hc'len⟩ := hwalk c hsuppA hCEself hdisj
  exact not_isBipartite_of_walk_odd c' (hc'len ▸ hodd) hb

/-- Tree-Branching Lemma `(★)`: any finite graph `H₀` inheriting the `f`-subgraph-bipartiteness
bound has a hitting set of size `≤ t` for all odd cycles of length `≤ L t`. -/
theorem tree_branching_hitting_sets {N : ℕ} (H₀ : SimpleGraph (Fin N))
    (hbound : ∀ A₀ : H₀.Subgraph,
      ∃ E₀ : Finset (Sym2 (Fin N)), (E₀ : Set (Sym2 (Fin N))) ⊆ A₀.edgeSet ∧
        (A₀.deleteEdges (E₀ : Set (Sym2 (Fin N)))).coe.IsBipartite ∧
        E₀.card ≤ f A₀.verts.ncard) :
    ∀ t : ℕ, ∃ T : Finset (Sym2 (Fin N)),
      (T : Set (Sym2 (Fin N))) ⊆ H₀.edgeSet ∧ T.card ≤ t ∧
        NoShortOddCycles (H₀.deleteEdges (T : Set (Sym2 (Fin N)))) (L t) := by
  classical
  intro t
  by_contra hnone
  let m := L t
  have hm2 : 2 ≤ m := by
    have := ten_le_L t
    omega
  have hcycle_of : ∀ T : Finset (Sym2 (Fin N)),
      (T : Set (Sym2 (Fin N))) ⊆ H₀.edgeSet → T.card ≤ t →
      ∃ (a : Fin N) (c : (H₀.deleteEdges (T : Set (Sym2 (Fin N)))).Walk a a),
        c.IsCycle ∧ Odd c.length ∧ c.length ≤ m := by
    intro T hTsub hTcard
    have hno : ¬ NoShortOddCycles (H₀.deleteEdges (T : Set (Sym2 (Fin N)))) m :=
      fun hns => hnone ⟨T, hTsub, hTcard, hns⟩
    unfold NoShortOddCycles at hno
    push Not at hno
    exact hno
  have hind : ∀ (s : ℕ) (T : Finset (Sym2 (Fin N))),
      (T : Set (Sym2 (Fin N))) ⊆ H₀.edgeSet → T.card + s = t →
      ∃ A : H₀.Subgraph,
        Disjoint (T : Set (Sym2 (Fin N))) A.edgeSet ∧
        A.verts.ncard + m ≤ 2 * m ^ (s + 1) ∧
        ∀ E : Finset (Sym2 (Fin N)),
          (A.deleteEdges (E : Set (Sym2 (Fin N)))).coe.IsBipartite → s + 1 ≤ E.card := by
    intro s
    induction s with
    | zero =>
      intro T hTsub hTcard
      have hle : T.card ≤ t := by omega
      obtain ⟨a, c, hc, hodd, hclen⟩ := hcycle_of T hTsub hle
      let C := cycleSubgraph H₀ (T : Set (Sym2 (Fin N))) c
      refine ⟨C, cycleSubgraph_disjoint H₀ _ c, ?_, ?_⟩
      · have hv := cycleSubgraph_verts_ncard_le H₀ _ c hc
        dsimp only [C]
        change (cycleSubgraph H₀ (T : Set (Sym2 (Fin N))) c).verts.ncard + m ≤ 2 * m ^ 1
        rw [pow_one]
        omega
      · intro E hEbip
        obtain ⟨e, heE, _⟩ := cycleSubgraph_not_bipartite_of_disjoint hodd le_rfl hEbip
        exact Finset.card_pos.mpr ⟨e, heE⟩
    | succ s ih =>
      intro T hTsub hTcard
      have hle : T.card ≤ t := by omega
      obtain ⟨a, c, hc, hodd, hclen⟩ := hcycle_of T hTsub hle
      let C := cycleSubgraph H₀ (T : Set (Sym2 (Fin N))) c
      let Ec : Finset (Sym2 (Fin N)) := c.edges.toFinset
      have hEc_sub : ∀ e ∈ Ec, e ∈ H₀.edgeSet ∧ e ∉ T := by
        intro e he
        rw [List.mem_toFinset] at he
        induction e using Sym2.ind with | _ u v =>
        have hadj := c.adj_of_mem_edges he
        rw [deleteEdges_adj] at hadj
        exact ⟨hadj.1, hadj.2⟩
      have hbranch : ∀ e ∈ Ec, ∃ A_e : H₀.Subgraph,
          Disjoint (insert e (T : Set (Sym2 (Fin N)))) A_e.edgeSet ∧
          A_e.verts.ncard + m ≤ 2 * m ^ (s + 1) ∧
          ∀ E : Finset (Sym2 (Fin N)),
            (A_e.deleteEdges (E : Set (Sym2 (Fin N)))).coe.IsBipartite → s + 1 ≤ E.card := by
        intro e he
        obtain ⟨heH, henT⟩ := hEc_sub e he
        have hT'sub : ((insert e T : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) ⊆ H₀.edgeSet := by
          rw [Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨heH, hTsub⟩
        have hT'card : (insert e T).card + s = t := by
          rw [Finset.card_insert_of_notMem henT]
          omega
        simpa [Finset.coe_insert] using ih (insert e T) hT'sub hT'card
      let g : Sym2 (Fin N) → H₀.Subgraph := fun e =>
        if h : e ∈ Ec then Classical.choose (hbranch e h) else ⊥
      have hg_spec : ∀ (e : Sym2 (Fin N)) (he : e ∈ Ec),
          Disjoint (insert e (T : Set (Sym2 (Fin N)))) (g e).edgeSet ∧
          (g e).verts.ncard + m ≤ 2 * m ^ (s + 1) ∧
          ∀ E : Finset (Sym2 (Fin N)),
            ((g e).deleteEdges (E : Set (Sym2 (Fin N)))).coe.IsBipartite → s + 1 ≤ E.card := by
        intro e he
        dsimp only [g]
        rw [dif_pos he]
        exact Classical.choose_spec (hbranch e he)
      let A : H₀.Subgraph := C ⊔ Ec.sup g
      refine ⟨A, ?_, ?_, ?_⟩
      · rw [Subgraph.edgeSet_sup, Set.disjoint_union_right]
        refine ⟨cycleSubgraph_disjoint H₀ _ c, ?_⟩
        refine disjoint_edgeSet_finset_sup_subgraph Ec g _ fun e he => ?_
        have hd := (hg_spec e he).1
        exact hd.mono_left (Set.subset_insert e _)
      · have hverts_le : A.verts.ncard ≤ C.verts.ncard + (Ec.sup g).verts.ncard := by
          rw [Subgraph.verts_sup]
          exact Set.ncard_union_le _ _
        have hsup_le : (Ec.sup g).verts.ncard ≤ ∑ e ∈ Ec, (g e).verts.ncard :=
          verts_finset_sup_subgraph_ncard_le Ec g (fun _ _ => Set.toFinite _)
        have hC_le : C.verts.ncard ≤ m := (cycleSubgraph_verts_ncard_le H₀ _ c hc).trans hclen
        have hEc_card_eq : Ec.card = c.length := by
          dsimp [Ec]
          rw [List.toFinset_card_of_nodup hc.isCircuit.isTrail.edges_nodup, Walk.length_edges]
        have hEc_ge2 : 2 ≤ Ec.card := by
          rw [hEc_card_eq]
          exact le_trans (by decide) hc.three_le_length
        have hEc_le_m : Ec.card ≤ m := hEc_card_eq ▸ hclen
        have hsum_m : C.verts.ncard + m ≤ ∑ _e ∈ Ec, m := by
          rw [Finset.sum_const, smul_eq_mul]
          have : 2 * m ≤ Ec.card * m := Nat.mul_le_mul_right m hEc_ge2
          omega
        have hsum_ge : ∑ e ∈ Ec, ((g e).verts.ncard + m) ≤ Ec.card * (2 * m ^ (s + 1)) := by
          calc ∑ e ∈ Ec, ((g e).verts.ncard + m)
              ≤ ∑ _e ∈ Ec, (2 * m ^ (s + 1)) := Finset.sum_le_sum fun e he => (hg_spec e he).2.1
            _ = Ec.card * (2 * m ^ (s + 1)) := by rw [Finset.sum_const, smul_eq_mul]
        have hsum_split : ∑ e ∈ Ec, ((g e).verts.ncard + m) =
            (∑ e ∈ Ec, (g e).verts.ncard) + ∑ _e ∈ Ec, m := Finset.sum_add_distrib
        have hmul_le : Ec.card * (2 * m ^ (s + 1)) ≤ m * (2 * m ^ (s + 1)) :=
          Nat.mul_le_mul_right _ hEc_le_m
        have hpow : m * (2 * m ^ (s + 1)) = 2 * m ^ (s + 2) := by
          rw [pow_succ']
          ring
        change A.verts.ncard + m ≤ 2 * m ^ (s + 2)
        omega
      · intro E hEbip
        obtain ⟨e, heE, heC⟩ := cycleSubgraph_not_bipartite_of_disjoint hodd le_sup_left hEbip
        have heEc : e ∈ Ec := by
          dsimp [Ec]
          rw [List.mem_toFinset]
          induction e using Sym2.ind with | _ u v =>
          exact heC
        have hgeA : g e ≤ A := (le_finset_sup_subgraph Ec g heEc).trans le_sup_right
        have hd_ge : Disjoint ({e} : Set (Sym2 (Fin N))) (g e).edgeSet := by
          rw [Set.disjoint_singleton_left]
          intro hemem
          exact (Set.disjoint_left.mp (hg_spec e heEc).1) (Set.mem_insert e _) hemem
        let E' := E.erase e
        have hdel_eq : (g e).deleteEdges (E' : Set (Sym2 (Fin N))) =
            (g e).deleteEdges (E : Set (Sym2 (Fin N))) := by
          ext u v
          · rfl
          · simp only [Subgraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_erase, E']
            constructor
            · rintro ⟨hguv, hne⟩
              refine ⟨hguv, fun hmem => ?_⟩
              by_cases heq : s(u, v) = e
              · have hemem' : e ∈ (g e).edgeSet := heq ▸ hguv
                exact (Set.disjoint_left.mp hd_ge) (Set.mem_singleton e) hemem'
              · exact hne ⟨heq, hmem⟩
            · rintro ⟨hguv, hn⟩
              exact ⟨hguv, fun ⟨_, hmem⟩ => hn hmem⟩
        have hsub_del : (g e).deleteEdges (E : Set (Sym2 (Fin N))) ≤
            A.deleteEdges (E : Set (Sym2 (Fin N))) :=
          ⟨hgeA.1, fun _ _ h => ⟨hgeA.2 h.1, h.2⟩⟩
        have hEbip' : ((g e).deleteEdges (E' : Set (Sym2 (Fin N)))).coe.IsBipartite := by
          rw [hdel_eq]
          exact ⟨hEbip.some.comap (Subgraph.inclusion hsub_del)⟩
        have hcard' := (hg_spec e heEc).2.2 E' hEbip'
        have herase : E'.card + 1 = E.card := Finset.card_erase_add_one heE
        omega
  obtain ⟨A, _, hAverts, hAE⟩ := hind t ∅ (by simp) (by simp)
  have hA_le : A.verts.ncard ≤ L' t := by
    unfold L'
    change A.verts.ncard + m ≤ 2 * m ^ (t + 1) at hAverts
    dsimp only [m] at hAverts
    omega
  have hf_le : f A.verts.ncard ≤ t := f_le_of_le_L' hA_le
  obtain ⟨E₀, _, hE₀bip, hE₀card⟩ := hbound A
  have ht1 := hAE E₀ hE₀bip
  omega

/-- Transferring `InClassF` and `bDist` along a graph isomorphism. -/
lemma inClassF_of_iso {N M : ℕ} {H : SimpleGraph (Fin N)} {H' : SimpleGraph (Fin M)}
    (e : H ≃g H') (hH : InClassF H) : InClassF H' := by
  classical
  refine ⟨fun hcol => hH.1 (hcol.of_hom e.toHom), fun t => ?_⟩
  obtain ⟨T, hTsub, hTcard, hTcyc⟩ := hH.2 t
  let T' := T.image (Sym2.map e)
  refine ⟨T', ?_, (Finset.card_image_le.trans hTcard), ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, T'] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    induction y using Sym2.ind with | _ u v =>
    have hy' : H.Adj u v := hTsub hy
    simpa [Sym2.map_mk] using e.map_rel_iff.mpr hy'
  · let hom : H'.deleteEdges (T' : Set (Sym2 (Fin M))) →g
        H.deleteEdges (T : Set (Sym2 (Fin N))) :=
      ⟨e.symm, by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        refine ⟨e.symm.toHom.map_adj huv.1, fun hmem => huv.2 ?_⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, T']
        refine ⟨s(e.symm u, e.symm v), hmem, ?_⟩
        simp⟩
    have hinj : Function.Injective hom := fun _ _ h => e.symm.injective (by simpa [hom] using h)
    exact noShortOddCycles_of_hom hom hinj hTcyc

/-- Extracting a minimal counterexample `(bStar, NStar, H)` from `InClassF`. -/
theorem exists_minimal_inClassF {N₀ : ℕ} (H₀ : SimpleGraph (Fin N₀)) (hH₀ : InClassF H₀) :
    ∃ (bStar NStar : ℕ) (H : SimpleGraph (Fin NStar)),
      InClassF H ∧ bDist H = bStar ∧ 2 ≤ bStar ∧ H.Connected ∧
      (∀ (M : ℕ) (H' : SimpleGraph (Fin M)), InClassF H' → bStar ≤ bDist H') ∧
      (∀ (M : ℕ) (H' : SimpleGraph (Fin M)), InClassF H' → bDist H' = bStar → NStar ≤ M) := by
  classical
  have hb_ex : ∃ b : ℕ, ∃ (N : ℕ) (H : SimpleGraph (Fin N)), InClassF H ∧ bDist H = b :=
    ⟨bDist H₀, N₀, H₀, hH₀, rfl⟩
  let bStar := Nat.find hb_ex
  have hb_spec := Nat.find_spec hb_ex
  have hb_min : ∀ (M : ℕ) (H' : SimpleGraph (Fin M)), InClassF H' → bStar ≤ bDist H' :=
    fun M H' hH' => Nat.find_min' hb_ex ⟨M, H', hH', rfl⟩
  have hN_ex : ∃ N : ℕ, ∃ H : SimpleGraph (Fin N), InClassF H ∧ bDist H = bStar := hb_spec
  let NStar := Nat.find hN_ex
  obtain ⟨H, hHF, hHb⟩ := Nat.find_spec hN_ex
  have hN_min : ∀ (M : ℕ) (H' : SimpleGraph (Fin M)), InClassF H' → bDist H' = bStar → NStar ≤ M :=
    fun M H' hH' hbd => Nat.find_min' hN_ex ⟨H', hH', hbd⟩
  have h2le : 2 ≤ bStar := hHb ▸ two_le_bDist_of_not_colorable_three hHF.1
  have hconn : H.Connected := by
    have hne : Nonempty (Fin NStar) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hHF.1 (Colorable.of_isEmpty 3)
    have hcomp_ex : ∃ C : H.ConnectedComponent, ¬ C.toSimpleGraph.Colorable 3 := by
      by_contra hall
      push Not at hall
      exact hHF.1 (colorable_iff_forall_connectedComponent.mpr hall)
    obtain ⟨C, hCnc⟩ := hcomp_ex
    by_contra hnotconn
    have hnotpre : ¬ H.Preconnected := fun hp => by
      have : Nonempty (Fin NStar) := hne
      exact hnotconn ⟨hp⟩
    have hsub_strict : ∃ x : Fin NStar, x ∉ C.supp := by
      by_contra hall
      push Not at hall
      apply hnotpre
      intro u v
      have hu : u ∈ C.supp := hall u
      have hv : v ∈ C.supp := hall v
      rw [ConnectedComponent.mem_supp_iff] at hu hv
      exact ConnectedComponent.exact (hu.trans hv.symm)
    obtain ⟨x₀, hx₀⟩ := hsub_strict
    let S : Finset (Fin NStar) := C.supp.toFinset
    have hSlt : S.card < NStar := by
      have hssub : S ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ S, ?_⟩
        intro heq
        have hxS : x₀ ∈ S := heq ▸ Finset.mem_univ x₀
        exact hx₀ (by simpa [S] using hxS)
      simpa using Finset.card_lt_card hssub
    let eC : (C.supp : Set (Fin NStar)) ≃ Fin S.card := by
      have hset : (S : Set (Fin NStar)) = C.supp := by simp [S]
      exact (Equiv.setCongr hset.symm).trans S.equivFin
    let H' : SimpleGraph (Fin S.card) := C.toSimpleGraph.comap eC.symm
    have hι : Function.Injective (fun i : Fin S.card => (eC.symm i).1) :=
      fun i j h => eC.symm.injective (Subtype.ext h)
    let homH' : H' →g H := ⟨fun i => (eC.symm i).1, fun hij => hij⟩
    have hH'F : InClassF H' := by
      refine ⟨?_, fun t => ?_⟩
      · intro hcol
        apply hCnc
        exact hcol.of_hom ⟨eC, fun {a b} h => by simpa [H'] using h⟩
      · obtain ⟨T, hTsub, hTcard, hTcyc⟩ := hHF.2 t
        let T' := (Set.toFinite H'.edgeSet).toFinset.filter
          (fun e => Sym2.map homH' e ∈ T)
        refine ⟨T', ?_, ?_, ?_⟩
        · intro e he
          have he' := (Finset.mem_filter.mp he).1
          simpa using he'
        · have himg : (T'.image (Sym2.map homH') : Finset (Sym2 (Fin NStar))) ⊆ T := by
            intro y hy
            rw [Finset.mem_image] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            exact (Finset.mem_filter.mp hx).2
          have hcard_eq : (T'.image (Sym2.map homH')).card = T'.card :=
            Finset.card_image_of_injective _ (Sym2.map.injective hι)
          exact hcard_eq ▸ (Finset.card_le_card himg).trans hTcard
        · let hdel_hom : H'.deleteEdges (T' : Set (Sym2 (Fin S.card))) →g
              H.deleteEdges (T : Set (Sym2 (Fin NStar))) :=
            ⟨homH', by
              intro u v huv
              rw [deleteEdges_adj] at huv ⊢
              refine ⟨homH'.map_adj huv.1, fun hmem => huv.2 ?_⟩
              rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨?_, by simpa using hmem⟩
              simpa using huv.1⟩
          have hdel_inj : Function.Injective hdel_hom :=
            fun _ _ h => hι (by exact h)
          exact noShortOddCycles_of_hom hdel_hom hdel_inj hTcyc
    have hH'b_le : bDist H' ≤ bStar := by
      obtain ⟨E₀, hE₀sub, hE₀bip, hE₀card⟩ := exists_bDist_witness H
      let E₀' := (Set.toFinite H'.edgeSet).toFinset.filter
        (fun e => Sym2.map homH' e ∈ E₀)
      have hE₀'card : E₀'.card ≤ E₀.card := by
        have himg : E₀'.image (Sym2.map homH') ⊆ E₀ := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact (Finset.mem_filter.mp hx).2
        have hceq : (E₀'.image (Sym2.map homH')).card = E₀'.card :=
          Finset.card_image_of_injective _ (Sym2.map.injective hι)
        exact hceq ▸ Finset.card_le_card himg
      have hE₀'bip : (H'.deleteEdges (E₀' : Set (Sym2 (Fin S.card)))).IsBipartite := by
        obtain ⟨c⟩ := hE₀bip
        refine ⟨c.comap ⟨homH', fun huv => ?_⟩⟩
        rw [deleteEdges_adj] at huv ⊢
        refine ⟨homH'.map_adj huv.1, fun hmem => huv.2 ?_⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨by simpa using huv.1, by simpa using hmem⟩
      have hbd := bDist_le_of_isBipartite E₀' hE₀'bip
      omega
    have hH'b_eq : bDist H' = bStar := le_antisymm hH'b_le (hb_min S.card H' hH'F)
    have hleN := hN_min S.card H' hH'F hH'b_eq
    omega
  exact ⟨bStar, NStar, H, hHF, hHb, h2le, hconn, hb_min, hN_min⟩

end Erdos74Disproof
