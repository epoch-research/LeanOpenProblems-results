import Submission.EG184.Approx184Oracle
import Submission.EG184.Glue184

/-! # Stable closure of the sparse-ends path partition
No expansion or probability enters this file. `pack_of_oracle` is the finite,
quantitative local integration lemma. -/
open SimpleGraph
open scoped Classical

namespace EG184Work.CFS
variable {V : Type*} {G : SimpleGraph V} {U : Finset V} {L B : ℝ}

private theorem Return.mono {x y} {p : G.Walk x y} {S T : Finset V} (h : Return p S L)
    (hst : S ⊆ T) : Return p T L :=
  { h with inside := fun z hz hx hy ↦ hst (h.inside z hz hx hy) }

private theorem Return.outside {x y v} {p : G.Walk x y} (h : Return p U L)
    (hv : v ∉ U) (hm : v ∈ p.support) : v = x ∨ v = y := by
  by_contra! hn
  exact hv (h.inside v hm hn.1 hn.2)

/-- The length-two lower bound makes *every* edge on a return touch `U`. -/
private theorem Return.touches {x y v w} {p : G.Walk x y} (h : Return p U L)
    (he : s(v,w) ∈ p.edges) : v ∈ U ∨ w ∈ U := by
  by_contra! hn
  have hv := h.outside hn.1 (p.fst_mem_support_of_mem_edges he)
  have hw := h.outside hn.2 (p.snd_mem_support_of_mem_edges he)
  have hne := (p.adj_of_mem_edges he).ne
  have hbad : s(x,y) ∈ p.edges := by
    rcases hv with rfl | rfl <;> rcases hw with heq | heq <;> subst_vars <;>
      first | exact he | exact Sym2.eq_swap ▸ he | contradiction
  exact (Nat.ne_of_gt h.nontrivial) (h.simple.length_eq_one_of_mem_edges hbad)

variable {k : ℕ} {a b : Fin k → V}

/-- Insert one route while respecting every route already committed.  `ports v`
contains only one neighbor per previously routed index incident to `v`. -/
private theorem add_route (hO : ReturnOracle G U L B) (hL : 0 ≤ L) (hB : k * L ≤ B)
    (ha : ∀ i, a i ∉ U) (hb : ∀ i, b i ∉ U) (hne : ∀ i, a i ≠ b i)
    (hcap : ∀ v, (Finset.univ.filter fun i ↦ a i = v ∨ b i = v).card ≤ 4)
    (q : ∀ i, G.Walk (a i) (b i)) (S : Finset (Fin k))
    (hq : ∀ j ∈ S, Return (q j) U L) (i : Fin k) :
    ∃ r : G.Walk (a i) (b i), Return r U L ∧ ∀ j ∈ S, r.edges.Disjoint (q j).edges := by
  classical
  let ends (v : V) := S.filter fun j ↦ a j = v ∨ b j = v
  let port (v : V) (j : Fin k) := if a j = v then (q j).snd else (q j).penultimate
  let ports (v : V) := (ends v).image (port v)
  have four (v : V) : (ports v).card ≤ 4 :=
    Finset.card_image_le.trans <| (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.subset_univ S))).trans (hcap v)
  let W := (ports (a i) ∪ ports (b i)) ∩ U
  have hw : W.card ≤ 8 := (Finset.card_le_card Finset.inter_subset_left).trans <|
    (Finset.card_union_le ..).trans (Nat.add_le_add (four _) (four _))
  have portmem {j v w} (hj : j ∈ S) (hv : v ∉ U) (he : s(v,w) ∈ (q j).edges) : w ∈ ports v := by
    have h := hq j hj
    have hor := h.outside hv ((q j).fst_mem_support_of_mem_edges he)
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hor.imp Eq.symm Eq.symm⟩, ?_⟩
    by_cases hav : a j = v
    · rw [← hav] at he
      simpa [port, hav] using (h.simple.eq_snd_of_mem_edges he).symm
    · have hvb : v = b j := hor.resolve_left (Ne.symm hav)
      rw [hvb] at he
      simpa [port, hav] using (h.simple.eq_penultimate_of_mem_edges he).symm
  let D := S.biUnion fun j ↦ (q j).edges.toFinset
  let E := D.filter (Internal U)
  have hc : E.card ≤ ∑ j ∈ S, (q j).length := calc
    E.card ≤ D.card := Finset.card_filter_le ..
    _ ≤ ∑ j ∈ S, (q j).edges.toFinset.card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ (q j).edges.toFinset_card_le.trans_eq (q j).length_edges
  have hc' : (E.card : ℝ) ≤ ∑ j ∈ S, ((q j).length : ℝ) := by exact_mod_cast hc
  have hSc : (S.card : ℝ) ≤ k := by exact_mod_cast (by simpa using S.card_le_univ : S.card ≤ k)
  have hEB : (E.card : ℝ) ≤ B := calc
    _ ≤ ∑ j ∈ S, L := hc'.trans (Finset.sum_le_sum fun j hj ↦ (hq j hj).short)
    _ = (S.card : ℝ) * L := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hSc hL).trans hB
  have hvalid (e) (he : e ∈ E) : e ∈ G.edgeSet ∧ Internal U e := by
    obtain ⟨hd, hu⟩ := Finset.mem_filter.mp he
    obtain ⟨j, _, hje⟩ := Finset.mem_biUnion.mp hd
    exact ⟨(q j).edges_subset_edgeSet (List.mem_toFinset.mp hje), hu⟩
  obtain ⟨r, hr, havoid⟩ := hO _ _ (ha i) (hb i) (hne i) W Finset.inter_subset_right hw E hvalid hEB
  have hr' : Return r U L := hr.mono Finset.sdiff_subset
  refine ⟨r, hr', fun j hj ↦ List.disjoint_left.mpr ?_⟩
  intro e her hej
  induction e using Sym2.ind with | h v w =>
  have noCross {v w : V} (hru : s(v,w) ∈ r.edges) (hju : s(v,w) ∈ (q j).edges)
      (hv : v ∉ U) : False := by
    have hwU := (hr'.touches hru).resolve_left hv
    have hor := hr'.outside hv (r.fst_mem_support_of_mem_edges hru)
    have hwport := portmem hj hv hju
    have hwW : w ∈ W := Finset.mem_inter.mpr ⟨Finset.mem_union.mpr
      (hor.elim (fun e ↦ .inl (e ▸ hwport)) (fun e ↦ .inr (e ▸ hwport))), hwU⟩
    have hwgood := hr.inside w (r.snd_mem_support_of_mem_edges hru)
      (fun h ↦ ha i (h ▸ hwU)) (fun h ↦ hb i (h ▸ hwU))
    exact (Finset.mem_sdiff.mp hwgood).2 hwW
  by_cases hv : v ∈ U
  · by_cases hw' : w ∈ U
    · apply havoid _ her
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj, List.mem_toFinset.mpr hej⟩, ?_⟩
      intro z hz
      exact (Sym2.mem_iff.mp hz).elim (fun h ↦ h ▸ hv) (fun h ↦ h ▸ hw')
    · exact noCross (Sym2.eq_swap ▸ her) (Sym2.eq_swap ▸ hej) hw'
  · exact noCross her hej hv

/-- Greedy simultaneous routing. Earlier paths do not change at the insertion step. -/
theorem route_indices (hO : ReturnOracle G U L B) (hL : 0 ≤ L) (hB : k * L ≤ B)
    (ha : ∀ i, a i ∉ U) (hb : ∀ i, b i ∉ U) (hne : ∀ i, a i ≠ b i)
    (hcap : ∀ v, (Finset.univ.filter fun i ↦ a i = v ∨ b i = v).card ≤ 4)
    (init : ∀ i, G.Walk (a i) (b i)) : ∃ q : ∀ i, G.Walk (a i) (b i),
      (∀ i, Return (q i) U L) ∧ Pairwise fun i j ↦ (q i).edges.Disjoint (q j).edges := by
  classical
  have partialRoutes (S : Finset (Fin k)) : ∃ q : ∀ i, G.Walk (a i) (b i),
      (∀ i ∈ S, Return (q i) U L) ∧
        (S : Set (Fin k)).Pairwise fun i j ↦ (q i).edges.Disjoint (q j).edges := by
    induction S using Finset.induction with
    | empty => exact ⟨init, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨q, hq, hd⟩ := ih
      obtain ⟨r, hr, hrd⟩ := add_route hO hL hB ha hb hne hcap q S hq i
      let q' := Function.update q i r
      have eq_new : q' i = r := Function.update_self ..
      have eq_old {j} (hj : j ∈ S) : q' j = q j := Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj)) ..
      refine ⟨q', ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [eq_new] using hr
        · simpa only [eq_old hj] using hq j hj
      · intro u hu v hv huv
        by_cases hui : u = i
        · subst u
          have hvS := (Finset.mem_insert.mp hv).resolve_left huv.symm
          simpa only [eq_new, eq_old hvS] using hrd v hvS
        · have huS := (Finset.mem_insert.mp hu).resolve_left hui
          by_cases hvi : v = i
          · subst v; simpa only [eq_new, eq_old huS] using (hrd u huS).symm
          · have hvS := (Finset.mem_insert.mp hv).resolve_left hvi
            simpa only [eq_old huS, eq_old hvS] using hd huS hvS huv
  obtain ⟨q, hq, hd⟩ := partialRoutes Finset.univ
  exact ⟨q, fun i ↦ hq i (Finset.mem_univ _), fun _ _ hij ↦ hd (Finset.mem_univ _) (Finset.mem_univ _) hij⟩

private theorem start_not_tail {x y} {p : G.Walk x y} (hp : p.IsPath) : x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- An undirected edge touching `U` can be oriented with its first end in `U`.
This bound includes the empty graph and does not double-charge internal edges. -/
theorem card_edges_touching [Fintype V] (R : SimpleGraph V) (U : Finset V)
    (ht : ∀ x y, R.Adj x y → x ∈ U ∨ y ∈ U) : R.edgeFinset.card ≤ U.card * Fintype.card V := by
  classical
  let pairs := U ×ˢ (Finset.univ : Finset V)
  let f (z : V × V) := s(z.1,z.2)
  have hsub : R.edgeFinset ⊆ pairs.image f := by
    intro e he
    induction e using Sym2.ind with | h x y =>
      rcases ht x y (mem_edgeFinset.mp he) with hx | hy
      · exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y,x), Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, Sym2.eq_swap⟩
  simpa [pairs] using (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The spanning remainder after deleting the union of a family of ambient pieces. -/
noncomputable def remainder (A : Finset G.Subgraph) : SimpleGraph V :=
  G.deleteEdges (⋃ H ∈ A, H.edgeSet)

/-- The complementary graph has exactly the edge set of the packing, not just
the same cardinality. -/
theorem edgeUnion_sdiff_remainder (A : Finset G.Subgraph) :
    (⋃ H ∈ A, H.edgeSet) = (G \ remainder A).edgeSet := by
  rw [edgeSet_sdiff, remainder, edgeSet_deleteEdges]
  have h : (⋃ H ∈ A, H.edgeSet) ⊆ G.edgeSet := Set.iUnion₂_subset fun H _ ↦ H.edgeSet_subset
  ext e; simp only [Set.mem_sdiff]; tauto_set

/-- **Closing the local path partition.** Every edge not covered by these
edge-disjoint simple cycles touches `U`. Thus at most `|U| n` edges remain
and at most `2n` cycles have been used. -/
theorem pack_of_oracle [Fintype V] (hO : ReturnOracle G U L B) (hL : 0 ≤ L)
    (hB : 2 * (Fintype.card V : ℝ) * L ≤ B) :
    ∃ A : Finset G.Subgraph, IsPacking A ∧
      (∀ H ∈ A, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph = H) ∧
      A.card ≤ 2 * Fintype.card V ∧ (remainder A).edgeFinset.card ≤ U.card * Fintype.card V := by
  classical
  let T : Set V := (↑U : Set V)ᶜ
  let f := SimpleGraph.Embedding.induce (G := G) T
  obtain ⟨k, a, b, p, hk, hp, he, hc⟩ := exists_indexed_path_partition (G.induce T)
  let av (i : Fin k) := (a i).val
  let bv (i : Fin k) := (b i).val
  let P (i) : G.Walk (av i) (bv i) := (p i).map f.toHom
  have outsideA (i) : av i ∉ U := (a i).prop
  have outsideB (i) : bv i ∉ U := (b i).prop
  have sp (i) : (P i).IsPath := (hp i).1.map f.injective
  have neq (i) : av i ≠ bv i := fun eq ↦ Walk.not_nil_iff_lt_length.mpr (hp i).2
    ((hp i).1.nil_iff_eq.mpr (Subtype.ext eq))
  have hkn := hk.trans (Nat.mul_le_mul_left 2 (Fintype.card_le_of_injective _
    (Subtype.val_injective (p := T))))
  have cap (v : V) : (Finset.univ.filter fun i ↦ bv i = v ∨ av i = v).card ≤ 4 := by
    by_cases hv : v ∈ U
    · have ha' (i) : av i ≠ v := fun e ↦ outsideA i (e ▸ hv)
      have hb' (i) : bv i ≠ v := fun e ↦ outsideB i (e ▸ hv)
      simp [ha', hb']
    · simpa only [Subtype.ext_iff, av, bv, or_comm] using hc ⟨v,hv⟩
  have hbudget : (k : ℝ) * L ≤ B :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hL).trans hB
  obtain ⟨q, hq, hsep⟩ := route_indices hO hL hbudget outsideB outsideA (fun i ↦ (neq i).symm)
    cap (fun i ↦ (P i).reverse)
  have outsideP (i z) (hz : z ∈ (P i).support) : z ∉ U := by
    change z ∈ ((p i).map f.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
    exact v.prop
  let c (i) := (P i).append (q i)
  have cyc (i) : (c i).IsCycle := by
    apply (sp i).isCycle_append (hq i).simple _ (.inr (hq i).nontrivial)
    apply List.disjoint_left.mpr
    intro z hz hz'
    have hs := ((P i).mem_support_iff.mpr (.inr hz))
    have hor := (hq i).outside (outsideP i z hs) ((q i).mem_support_iff.mpr (.inr hz'))
    exact hor.elim (fun e ↦ start_not_tail (hq i).simple (e ▸ hz'))
      (fun e ↦ start_not_tail (sp i) (e ▸ hz))
  have psep {i j} (hij : i ≠ j) : (P i).edges.Disjoint (P j).edges := by
    apply List.disjoint_left.mpr
    intro e hi hj
    change e ∈ ((p i).map f.toHom).edges at hi
    change e ∈ ((p j).map f.toHom).edges at hj
    rw [Walk.edges_map] at hi hj
    obtain ⟨u, hui, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, hvj, heq⟩ := List.mem_map.mp hj
    have eq : v = u := Sym2.map.injective f.injective heq
    subst v
    exact hij (((he u).mp ((p i).edges_subset_edgeSet hui)).unique hui hvj)
  have pqsep (i j) : (P i).edges.Disjoint (q j).edges := by
    apply List.disjoint_left.mpr
    intro e h₁ h₂
    induction e using Sym2.ind with | h x y =>
      exact ((hq j).touches h₂).elim (outsideP i x ((P i).fst_mem_support_of_mem_edges h₁))
        (outsideP i y ((P i).snd_mem_support_of_mem_edges h₁))
  let H (i) := (c i).toSubgraph
  let A := Finset.univ.image H
  have good {J} (hJ : J ∈ A) : ∃ (v : V) (r : G.Walk v v), r.IsCycle ∧ r.toSubgraph = J := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    exact ⟨_, _, cyc i, rfl⟩
  have packing : IsPacking A := by
    constructor
    · intro J hJ; obtain ⟨v, r, hr, rfl⟩ := good hJ; exact isPiece_cycle r hr
    · intro J hJ K hK hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
      have hij := ne_of_apply_ne H hne
      apply Set.disjoint_left.mpr
      intro e h₁ h₂
      have he₁ := (c i).mem_edges_toSubgraph.mp h₁
      have he₂ := (c j).mem_edges_toSubgraph.mp h₂
      simp only [c, Walk.edges_append, List.mem_append] at he₁ he₂
      rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
      · exact List.disjoint_left.mp (psep hij) he₁ he₂
      · exact List.disjoint_left.mp (pqsep i j) he₁ he₂
      · exact List.disjoint_left.mp (pqsep j i) he₂ he₁
      · exact List.disjoint_left.mp (hsep hij) he₁ he₂
  have hAc : A.card ≤ k := Finset.card_image_le.trans_eq (by simp)
  refine ⟨A, packing, fun _ h ↦ good h, hAc.trans hkn, card_edges_touching _ _ ?_⟩
  intro x y hxy
  by_contra! hnot
  have hrem : s(x,y) ∈ (remainder A).edgeSet := hxy
  rw [remainder, edgeSet_deleteEdges] at hrem
  let x' : T := ⟨x,hnot.1⟩
  let y' : T := ⟨y,hnot.2⟩
  have hxy' : s(x',y') ∈ (G.induce T).edgeSet := (show G.Adj x y from hrem.1)
  obtain ⟨i, hi, _⟩ := (he _).mp hxy'
  have hi' : s(x,y) ∈ (P i).edges := by
    change s(x,y) ∈ ((p i).map f.toHom).edges
    rw [Walk.edges_map]; exact List.mem_map.mpr ⟨s(x',y'), hi, rfl⟩
  exact hrem.2 (Set.mem_iUnion₂.mpr ⟨H i, Finset.mem_image_of_mem H (Finset.mem_univ i),
    (c i).mem_edges_toSubgraph.mpr (Walk.edges_append .. ▸ List.mem_append_left _ hi')⟩)

theorem local_cost_of_oracle [Fintype V] (hO : ReturnOracle G U L B) (hL : 0 ≤ L)
    (hB : 2 * (Fintype.card V : ℝ) * L ≤ B) : ∃ R ≤ G,
    R.edgeFinset.card ≤ U.card * Fintype.card V ∧ cost (G \ R) ≤ 2 * Fintype.card V := by
  obtain ⟨A, hA, _, hc, hrem⟩ := pack_of_oracle hO hL hB
  exact ⟨remainder A, deleteEdges_le _, hrem,
    (hA.cost_le_card_of_edgeUnion (edgeUnion_sdiff_remainder A)).trans hc⟩

end EG184Work.CFS
