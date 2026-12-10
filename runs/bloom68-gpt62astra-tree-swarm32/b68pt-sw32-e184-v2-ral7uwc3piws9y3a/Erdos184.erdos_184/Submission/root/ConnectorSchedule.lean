import FormalConjecturesUtil

/-! # Scheduling paths through a common reservoir

Only edges within the reservoir itself and the first or last edge of a previous connector
can obstruct a new request.  At any terminal there is at most one such edge per old request.
-/

open SimpleGraph

namespace EG184

variable {V : Type*} {G : SimpleGraph V}

/-- A short path between two terminals, routed entirely via `U`.  We also prohibit a direct
terminal-to-terminal edge, including the case where it would be the whole path. -/
def ConnectorOK (U : Finset V) (L : ℕ) {a b : V} (q : G.Walk a b) : Prop :=
  q.IsPath ∧ q.length ≤ L ∧ (∀ z ∈ q.support, z = a ∨ z = b ∨ z ∈ U) ∧
    ∀ e ∈ q.edges, ∃ z ∈ U, z ∈ e

private lemma start_neighbor_unique {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {y z : V} (hy : s(a, y) ∈ p.edges) (hz : s(a, z) ∈ p.edges) : y = z := by
  cases p with
  | nil => simp at hy
  | @cons _ c _ h q =>
    have hnot := (Walk.cons_isPath_iff h q).mp hp |>.2
    have h1 {x : V} (hx : s(a, x) ∈ (q.cons h).edges) : x = c := by
      rw [Walk.edges_cons, List.mem_cons] at hx
      rcases hx with hxc | hx
      · grind [Sym2.eq_iff]
      · exact (hnot (q.fst_mem_support_of_mem_edges hx)).elim
    exact (h1 hy).trans (h1 hz).symm

private lemma endpoint_neighbor_unique {a b x : V} (p : G.Walk a b) (hp : p.IsPath)
    (hx : a = x ∨ b = x) {z w : V} (hz : s(x,z) ∈ p.edges) (hw : s(x,w) ∈ p.edges) : z = w := by
  rcases hx with rfl | rfl
  · exact start_neighbor_unique p hp hz hw
  · apply start_neighbor_unique p.reverse hp.reverse <;> simpa

open scoped Classical in
/-- Sequential routing of a finite set of requests.  The oracle need only avoid a small number
of vertices and internal edges: previously used terminal-to-reservoir edges are converted into
forbidden neighbors of the current terminals. -/
theorem route_connectors (G : SimpleGraph V) (U : Finset V) (L d : ℕ)
    {I : Type*} [Fintype I] (a b : I → V) (_ha : ∀ i, a i ∉ U) (_hb : ∀ i, b i ∉ U)
    (load : ∀ x, (Finset.univ.filter (fun i ↦ a i = x ∨ b i = x)).card ≤ d)
    (oracle : ∀ (i : I) (W : Finset V) (F : Finset (Sym2 V)), W ⊆ U → W.card ≤ 2*d →
      (∀ e ∈ F, ∀ z ∈ e, z ∈ U) → F.card ≤ Fintype.card I * L →
      ∃ q : G.Walk (a i) (b i), ConnectorOK U L q ∧
        (∀ z ∈ W, z ∉ q.support) ∧ ∀ e ∈ F, e ∉ q.edges) :
    ∃ q : (i : I) → G.Walk (a i) (b i), (∀ i, ConnectorOK U L (q i)) ∧
      Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet := by
  classical
  let X := fun i ↦ {p : G.Walk (a i) (b i) // ConnectorOK U L p}
  have seed (i : I) : Nonempty (X i) := by
    obtain ⟨p, hp, _⟩ := oracle i ∅ ∅ (by simp) (by simp) (by simp) (by simp)
    exact ⟨⟨p, hp⟩⟩
  suffices h : ∀ s : Finset I, ∃ r : (i : I) → X i,
      (s : Set I).PairwiseDisjoint (fun i ↦ (r i).1.edgeSet) by
    obtain ⟨r, hr⟩ := h Finset.univ
    exact ⟨fun i ↦ (r i).1, fun i ↦ (r i).2, fun i j hij ↦ hr (by simp) (by simp) hij⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨fun i ↦ (seed i).some, by simp⟩
  | insert i t hit ih =>
    obtain ⟨r, hr⟩ := ih
    let E := t.biUnion fun j ↦ (r j).1.edges.toFinset
    let F := E.filter fun e ↦ ∀ z ∈ e, z ∈ U
    have hF : F.card ≤ Fintype.card I * L := calc
      _ ≤ E.card := Finset.card_filter_le ..
      _ ≤ t.card * L := Finset.card_biUnion_le_card_mul _ _ _ (fun j _ ↦ calc
        _ ≤ (r j).1.edges.length := List.toFinset_card_le _
        _ = (r j).1.length := Walk.length_edges _
        _ ≤ L := (r j).2.2.1)
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    let T (x : V) := t.filter fun j ↦ a j = x ∨ b j = x
    let N (x : V) := (T x).biUnion fun j ↦ U.filter fun y ↦ s(x, y) ∈ (r j).1.edges
    have hN (x : V) : (N x).card ≤ d := calc
      _ ≤ (T x).card * 1 := Finset.card_biUnion_le_card_mul _ _ _ (by
        intro j hj
        apply Finset.card_le_one.mpr
        intro y hy z hz
        exact endpoint_neighbor_unique (r j).1 (r j).2.1 (Finset.mem_filter.mp hj).2
          (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2)
      _ = (T x).card := Nat.mul_one _
      _ ≤ _ := (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ t))).trans (load x)
    have hNU (x : V) : N x ⊆ U := by
      intro y hy
      obtain ⟨j, _, hy⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hy).1
    let W := N (a i) ∪ N (b i)
    have hW : W.card ≤ 2*d := (Finset.card_union_le _ _).trans (by have := hN (a i); have := hN (b i); omega)
    obtain ⟨q, hq, hqW, hqF⟩ := oracle i W F (Finset.union_subset (hNU _) (hNU _)) hW
      (fun _ he ↦ (Finset.mem_filter.mp he).2) hF
    have hDisj (j : I) (hj : j ∈ t) : Disjoint q.edgeSet (r j).1.edgeSet := by
      apply Set.disjoint_left.mpr
      intro e hEq hej
      have heE : e ∈ E := Finset.mem_biUnion.mpr ⟨j, hj, List.mem_toFinset.mpr hej⟩
      by_cases hin : ∀ z ∈ e, z ∈ U
      · exact hqF _ (Finset.mem_filter.mpr ⟨heE, hin⟩) hEq
      · push Not at hin
        obtain ⟨x, hxe, hxU⟩ := hin
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
        have hxe : x ∈ s(x, y) := by simp
        have hye : y ∈ s(x, y) := by simp
        obtain ⟨u, huU, hue⟩ := hq.2.2.2 _ hEq
        have hyU : y ∈ U := by rcases Sym2.mem_iff.mp hue with rfl | rfl <;> tauto
        have hxj : a j = x ∨ b j = x := by
          have := (r j).2.2.2.1 x (Walk.mem_support_of_mem_edges hej hxe)
          tauto
        have hyn : y ∈ N x := Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨hj, hxj⟩, Finset.mem_filter.mpr ⟨hyU, hej⟩⟩
        have hxi := hq.2.2.1 x (Walk.mem_support_of_mem_edges hEq hxe)
        have hyW : y ∈ W := by
          rcases hxi with rfl | rfl | h
          · exact Finset.mem_union_left _ hyn
          · exact Finset.mem_union_right _ hyn
          · contradiction
        exact hqW _ hyW (Walk.mem_support_of_mem_edges hEq hye)
    let q' : X i := ⟨q, hq⟩
    refine ⟨Function.update r i q', ?_⟩
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    have hjne (j : I) (hj : j ∈ t) : j ≠ i := fun h ↦ hit (h ▸ hj)
    constructor
    · intro j hj k hk hjk
      simpa only [Function.onFun, Function.update_of_ne (hjne j hj), Function.update_of_ne (hjne k hk)] using hr hj hk hjk
    · intro j hj _
      simpa only [Function.update_self, Function.update_of_ne (hjne j hj)] using hDisj j hj

end EG184
