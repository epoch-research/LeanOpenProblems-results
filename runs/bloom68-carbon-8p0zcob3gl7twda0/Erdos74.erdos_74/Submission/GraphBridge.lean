import Submission.ConcentricShells

/-!
# Bridge from Local Bipartite Edge-Deletion Bounds to Global 3-Colorability

Combines the bounded-branching hitting-set kernel (`Submission.HittingSet`), the concentric-shell
3-coloring theorem (`Submission.ConcentricShells`), and Rado/De Bruijn–Erdős compactness
(`Finset.rado_selection_subtype`) to prove that any graph `G` (finite or infinite, in any universe)
whose finite `n`-vertex induced subgraphs can be made bipartite by deleting at most `thresholdF n`
edges is `3`-colorable.
-/

namespace Erdos74Proof

open SimpleGraph

section WalkHelpers

private lemma finite_induce_edgeSet {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    (((⊤ : G.Subgraph).induce (U : Set V)).edgeSet).Finite := by
  classical
  let pairs : Finset (Sym2 V) := (U ×ˢ U).image (fun p ↦ s(p.1, p.2))
  refine pairs.finite_toSet.subset ?_
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : ((⊤ : G.Subgraph).induce (U : Set V)).Adj u v := he
    have hu : u ∈ U := by
      have := ((⊤ : G.Subgraph).induce (U : Set V)).edge_vert hadj
      simpa using this
    have hv : v ∈ U := by
      have := ((⊤ : G.Subgraph).induce (U : Set V)).edge_vert hadj.symm
      simpa using this
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, pairs]
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

private lemma map_deleteEdges_not_mem {W : Type*} {H : SimpleGraph W} {T : Finset (Sym2 W)} :
    ∀ {u v : W} (p : (H.deleteEdges (T : Set (Sym2 W))).Walk u v) {e : Sym2 W},
      e ∈ (p.map (Hom.ofLE (deleteEdges_le (T : Set (Sym2 W))))).edges → e ∉ T
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons hab q, e, he => by
    simp only [Walk.map_cons, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hrest
    · rw [deleteEdges_adj] at hab
      exact hab.2
    · exact map_deleteEdges_not_mem q hrest

private def liftWalkToInducedDeleted {W : Type*} {H : SimpleGraph W}
    {T : Finset (Sym2 W)} {U : Finset W} :
    ∀ {u v : W} (p : H.Walk u v)
      (hsupp : ∀ z ∈ p.support, z ∈ U)
      (_hedges : ∀ e ∈ p.edges, e ∉ T),
      ((H.deleteEdges (T : Set (Sym2 W))).induce (U : Set W)).Walk
        ⟨u, hsupp u (Walk.start_mem_support p)⟩
        ⟨v, hsupp v (Walk.end_mem_support p)⟩
  | _, _, .nil, _, _ => .nil
  | a, _, @Walk.cons _ _ _ b _ hab q, hsupp, hedges =>
    have hnotT : s(a, b) ∉ T := hedges s(a, b) (by simp)
    have hadj_del : ((H.deleteEdges (T : Set (Sym2 W))).induce (U : Set W)).Adj
        ⟨a, hsupp a (by simp)⟩ ⟨b, hsupp b (by simp [Walk.start_mem_support q])⟩ := by
      change (H.deleteEdges (T : Set (Sym2 W))).Adj a b
      rw [deleteEdges_adj]
      exact ⟨hab, hnotT⟩
    .cons hadj_del (liftWalkToInducedDeleted q
      (fun z hz ↦ hsupp z (by simp [hz]))
      (fun e he ↦ hedges e (by simp [he])))

private lemma liftWalkToInducedDeleted_length {W : Type*} {H : SimpleGraph W}
    {T : Finset (Sym2 W)} {U : Finset W} :
    ∀ {u v : W} (p : H.Walk u v)
      (hsupp : ∀ z ∈ p.support, z ∈ U)
      (hedges : ∀ e ∈ p.edges, e ∉ T),
      (liftWalkToInducedDeleted p hsupp hedges).length = p.length
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ q, hsupp, hedges => by
    change (liftWalkToInducedDeleted q _ _).length + 1 = q.length + 1
    rw [liftWalkToInducedDeleted_length q]

end WalkHelpers

/-- Every finite induced subgraph `G.induce S` is `3`-colorable under the local bipartite
edge-deletion bound `thresholdF`. -/
theorem colorable_three_induce_finset {V : Type*} (G : SimpleGraph V)
    (hlocal : ∀ (U : Finset V), ∃ (E : Set (Sym2 V)),
      E ⊆ ((⊤ : G.Subgraph).induce (U : Set V)).edgeSet ∧
      E.ncard ≤ thresholdF U.card ∧
      IsBipartite (((⊤ : G.Subgraph).induce (U : Set V)).deleteEdges E).coe)
    (S : Finset V) :
    (G.induce (S : Set V)).Colorable 3 := by
  classical
  let W := {v : V // v ∈ S}
  let H : SimpleGraph W := G.induce (S : Set V)

  -- Step 1: Transfer hlocal to subsets U' : Finset W of H
  have hH_local : ∀ (U' : Finset W), ∃ (T' : Finset (Sym2 W)),
      T'.card ≤ thresholdF U'.card ∧
      ((H.deleteEdges (T' : Set (Sym2 W))).induce (U' : Set W)).Colorable 2 := by
    intro U'
    let U : Finset V := U'.image Subtype.val
    have hUcard : U.card = U'.card := Finset.card_image_of_injective U' Subtype.val_injective
    obtain ⟨E, hE_sub, hE_ncard, hE_bip⟩ := hlocal U
    have hE_fin : E.Finite := (finite_induce_edgeSet G U).subset hE_sub
    let T' : Finset (Sym2 W) :=
      (Finset.univ : Finset (Sym2 W)).filter (fun e ↦ Sym2.map Subtype.val e ∈ E)
    have hT'_card : T'.card ≤ thresholdF U'.card := by
      have hinj : Function.Injective (Sym2.map (Subtype.val : W → V)) :=
        Sym2.map.injective Subtype.val_injective
      have himg_card : (T'.image (Sym2.map Subtype.val)).card = T'.card :=
        Finset.card_image_of_injective T' hinj
      have himg_sub : ((T'.image (Sym2.map Subtype.val) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ E := by
        intro e he
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, T'] at he
        obtain ⟨e', he', rfl⟩ := he
        exact he'
      have hle_ncard : T'.card ≤ E.ncard := by
        rw [← himg_card, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard himg_sub hE_fin
      rw [← hUcard]
      exact hle_ncard.trans hE_ncard
    refine ⟨T', hT'_card, ?_⟩
    obtain ⟨c_bip⟩ := hE_bip
    let toSubVert : ↥(U' : Set W) → (((⊤ : G.Subgraph).induce (U : Set V)).deleteEdges E).verts :=
      fun x ↦ ⟨x.1.1, by
        change x.1.1 ∈ (U : Set V)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, U]
        exact ⟨x.1, x.2, rfl⟩⟩
    refine ⟨Coloring.mk (fun x ↦ c_bip (toSubVert x)) ?_⟩
    intro x y hadj
    apply c_bip.valid
    change (((⊤ : G.Subgraph).induce (U : Set V)).deleteEdges E).Adj (toSubVert x).1 (toSubVert y).1
    have hadj' : (H.deleteEdges (T' : Set (Sym2 W))).Adj x.1 y.1 := hadj
    rw [deleteEdges_adj] at hadj'
    obtain ⟨hGadj, hnotT'⟩ := hadj'
    have hnotE : s(x.1.1, y.1.1) ∉ E := by
      intro hmemE
      apply hnotT'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T']
      simpa using hmemE
    rw [Subgraph.deleteEdges_adj]
    refine ⟨?_, hnotE⟩
    rw [Subgraph.induce_adj]
    refine ⟨?_, ?_, hGadj⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, U]
      exact ⟨x.1, x.2, rfl⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, U]
      exact ⟨y.1, y.2, rfl⟩

  -- Step 2: Establish the multi-scale Pure Transversal Property (𝒯) on H via hitting_set_kernel
  have h_transversal : ∀ k : ℕ, ∃ Tk : Finset (Sym2 W),
      Tk.card ≤ k ∧
      ∀ (u : W) (w : (H.deleteEdges (Tk : Set (Sym2 W))).Walk u u),
        Odd w.length → M k < w.length := by
    intro k
    by_contra hnot
    let α := Σ u : W, {w : H.Walk u u // Odd w.length ∧ w.length ≤ M k}
    let E_of : α → Finset (Sym2 W) := fun a ↦ a.2.1.edges.toFinset
    let V_of : α → Finset W := fun a ↦ a.2.1.support.toFinset
    have hE_card : ∀ a : α, (E_of a).card ≤ M k := by
      intro a
      calc
        a.2.1.edges.toFinset.card ≤ a.2.1.edges.length := List.toFinset_card_le _
        _ = a.2.1.length := Walk.length_edges _
        _ ≤ M k := a.2.2.2
    have hV_card : ∀ a : α, (V_of a).card ≤ M k + 1 := by
      intro a
      calc
        a.2.1.support.toFinset.card ≤ a.2.1.support.length := List.toFinset_card_le _
        _ = a.2.1.length + 1 := Walk.length_support _
        _ ≤ M k + 1 := Nat.add_le_add_right a.2.2.2 1
    have h_no_hit : ∀ T : Finset (Sym2 W), T.card ≤ k →
        ∃ a : α, True ∧ Disjoint T (E_of a) := by
      intro T hT
      have hex : ∃ (u : W) (w : (H.deleteEdges (T : Set (Sym2 W))).Walk u u),
          Odd w.length ∧ w.length ≤ M k := by
        by_contra hall
        apply hnot
        refine ⟨T, hT, fun u w hwOdd ↦ ?_⟩
        by_contra hle
        exact hall ⟨u, w, hwOdd, Nat.not_lt.mp hle⟩
      obtain ⟨u, w, hwOdd, hwLe⟩ := hex
      let wH : H.Walk u u := w.map (Hom.ofLE (deleteEdges_le (T : Set (Sym2 W))))
      have hwH_len : wH.length = w.length := Walk.length_map _ _
      refine ⟨⟨u, ⟨wH, ?_, ?_⟩⟩, trivial, ?_⟩
      · rwa [hwH_len]
      · rwa [hwH_len]
      · rw [Finset.disjoint_left]
        intro e heT heW
        simp only [E_of, List.mem_toFinset] at heW
        exact map_deleteEdges_not_mem w heW heT
    obtain ⟨L, _, hL_len, hL_hit⟩ :=
      hitting_set_kernel E_of (M k) (two_le_M k) hE_card k (fun _ ↦ True) h_no_hit
    let U' : Finset W := L.foldr (fun a acc ↦ V_of a ∪ acc) ∅
    have hU'_le_B : U'.card ≤ B k := by
      have h1 : U'.card ≤ (M k + 1) * L.length := card_foldr_union_le V_of (M k + 1) hV_card L
      have h2 : L.length ≤ M k ^ (k + 1) := by omega
      unfold B
      exact h1.trans (Nat.mul_le_mul_left (M k + 1) h2)
    have hf_le : thresholdF U'.card ≤ k := thresholdF_le_of_le_B hU'_le_B
    obtain ⟨T', hT'_card, hT'_col⟩ := hH_local U'
    obtain ⟨a, haL, ha_disj⟩ := hL_hit T' (hT'_card.trans hf_le)
    have hsupp_in : ∀ z ∈ a.2.1.support, z ∈ U' := by
      intro z hz
      have hzV : z ∈ V_of a := List.mem_toFinset.mpr hz
      exact mem_foldr_union_of_mem V_of haL hzV
    have hedges_out : ∀ e ∈ a.2.1.edges, e ∉ T' := by
      intro e he heT'
      exact Finset.disjoint_left.mp ha_disj heT' (List.mem_toFinset.mpr he)
    let wSub := liftWalkToInducedDeleted a.2.1 hsupp_in hedges_out
    have hwSub_odd : Odd wSub.length := by
      rw [liftWalkToInducedDeleted_length]
      exact a.2.2.1
    have hwSub_even : Even wSub.length :=
      (SimpleGraph.two_colorable_iff_forall_loop_even.mp hT'_col) _ wSub
    exact (Nat.not_even_iff_odd.mpr hwSub_odd) hwSub_even

  -- Step 3: Assemble T 0, ..., T D with D = |Sym2 W| and apply colorable_three_of_transversals
  let D : ℕ := (Finset.univ : Finset (Sym2 W)).card
  let T : ℕ → Finset (Sym2 W) := fun k ↦
    if k = 0 then ∅
    else if k = D then Finset.univ
    else (h_transversal k).choose
  have hT0 : T 0 = ∅ := by simp [T]
  have hTcard : ∀ k ≤ D, (T k).card ≤ k := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [T, hk0]
    · by_cases hkD : k = D
      · dsimp [T]
        rw [if_neg hk0, if_pos hkD]
        exact le_of_eq hkD.symm
      · simp only [T, if_neg hk0, if_neg hkD]
        exact (h_transversal k).choose_spec.1
  have hTD : (H.deleteEdges (T D : Set (Sym2 W))).Colorable 2 := by
    have hTD_univ : T D = (Finset.univ : Finset (Sym2 W)) := by
      by_cases hD0 : D = 0
      · have hempty : (Finset.univ : Finset (Sym2 W)) = ∅ := Finset.card_eq_zero.mp hD0
        simp [T, hD0, hempty]
      · simp [T, hD0]
    rw [hTD_univ]
    refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
    intro u v hadj
    rw [deleteEdges_adj] at hadj
    exact False.elim (hadj.2 (by simp))
  have hTodd : ∀ m < D, ∀ (u : W) (w : (H.deleteEdges (T m : Set (Sym2 W))).Walk u u),
      Odd w.length → M m < w.length := by
    intro m hm u w hwOdd
    by_cases hm0 : m = 0
    · subst hm0
      have h0_empty : (h_transversal 0).choose = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp (h_transversal 0).choose_spec.1)
      have hTm : T 0 = (h_transversal 0).choose := by
        dsimp [T]
        exact h0_empty.symm
      -- Transport w along T 0 = (h_transversal 0).choose
      have hsub : H.deleteEdges (T 0 : Set (Sym2 W)) ≤
          H.deleteEdges ((h_transversal 0).choose : Set (Sym2 W)) := by
        rw [hTm]
      let w' := w.map (Hom.ofLE hsub)
      have hw'_len : w'.length = w.length := Walk.length_map _ _
      rw [← hw'_len]
      exact (h_transversal 0).choose_spec.2 u w' (hw'_len.symm ▸ hwOdd)
    · have hmD : m ≠ D := ne_of_lt hm
      have hTm : T m = (h_transversal m).choose := by simp [T, hm0, hmD]
      have hsub : H.deleteEdges (T m : Set (Sym2 W)) ≤
          H.deleteEdges ((h_transversal m).choose : Set (Sym2 W)) := by
        rw [hTm]
      let w' := w.map (Hom.ofLE hsub)
      have hw'_len : w'.length = w.length := Walk.length_map _ _
      rw [← hw'_len]
      exact (h_transversal m).choose_spec.2 u w' (hw'_len.symm ▸ hwOdd)

  exact colorable_three_of_transversals H D T hT0 hTcard hTD hTodd

/-- **Global 3-Colorability Theorem (Universe-Polymorphic)**:
Any graph `G : SimpleGraph V` (`V : Type u`) whose finite `n`-vertex induced subgraphs can be
made bipartite by deleting at most `thresholdF n` edges is `3`-colorable. -/
theorem colorable_three_of_local_bipartite_dist.{u} {V : Type u} (G : SimpleGraph V)
    (hlocal : ∀ (U : Finset V), ∃ (E : Set (Sym2 V)),
      E ⊆ ((⊤ : G.Subgraph).induce (U : Set V)).edgeSet ∧
      E.ncard ≤ thresholdF U.card ∧
      IsBipartite (((⊤ : G.Subgraph).induce (U : Set V)).deleteEdges E).coe) :
    G.Colorable 3 := by
  classical
  have hfin : ∀ s : Finset V, (G.induce (s : Set V)).Colorable 3 :=
    colorable_three_induce_finset G hlocal
  let g : (s : Finset V) → (a : s) → Fin 3 := fun s a ↦ (hfin s).some a
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin 3) g
  refine ⟨Coloring.mk χ ?_⟩
  intro u v hadj
  obtain ⟨t, hst, ht_eq⟩ := hχ {u, v}
  have hu_mem : u ∈ ({u, v} : Finset V) := by simp
  have hv_mem : v ∈ ({u, v} : Finset V) := by simp
  have hχu : χ u = (hfin t).some ⟨u, hst hu_mem⟩ := ht_eq ⟨u, hu_mem⟩
  have hχv : χ v = (hfin t).some ⟨v, hst hv_mem⟩ := ht_eq ⟨v, hv_mem⟩
  rw [hχu, hχv]
  exact (hfin t).some.valid hadj

end Erdos74Proof
