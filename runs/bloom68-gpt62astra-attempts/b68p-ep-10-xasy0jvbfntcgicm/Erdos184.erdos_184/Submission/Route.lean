import Submission.RoutingDefs

/-! # Routing one class through pooled returns -/

open Finset SimpleGraph

namespace EGSolve.Pool

variable {V : Type*} [Fintype V]

open Classical in
/-- A single link, recording the set to charge against the vertex-fault budget. -/
private structure Strand (G F : SimpleGraph V) (R : Finset V) (cost : ℕ) (x y : V) where
  walk : G.Walk x y
  simple : walk.IsPath
  sites : Finset V
  sites_sub : sites ⊆ R
  size : sites.card ≤ cost
  cover : ∀ z ∈ walk.support, z ∈ ({x, y} : Finset V) ∨ z ∈ sites
  surviving : walk.toSubgraph.spanningCoe ≤ G \ F
  touches : ∀ ⦃v w⦄, walk.toSubgraph.Adj v w → v ∈ R ∨ w ∈ R

open Classical in
/-- Take both spokes and the middle walk with exactly the same faults. Only the
middle support is charged, even when the two ports coincide. -/
private theorem strand_avoiding {G F : SimpleGraph V} {U R : Finset V}
    {P : Finset (Finset V)} {q d k D : ℕ} (p : Sampling.Pooled G U P R q d k D)
    (hF : F.maxDegree ≤ D / 100) (Z : Finset V) (hZ : Z.card ≤ k / 1000)
    {x y : V} (hx : x ∉ R) (hy : y ∉ R) (hxy : x ≠ y)
    {B : Finset V} (hB : B ∈ P) (hxB : x ∈ B) (hyB : y ∈ B) :
    ∃ s : Strand G F R (40*q + 1) x y, Disjoint s.sites Z := by
  classical
  have b := p.block B hB
  obtain ⟨a, ha, hxa⟩ := b.spokes Z F hZ hF x hxB
  obtain ⟨c, hc, hyc⟩ := b.spokes Z F hZ hF y hyB
  obtain ⟨mid, hm, hlen, hloc⟩ := b.physical_path Z F hZ hF ha hc
  have hr (z) (hz : z ∈ mid.support) : z ∈ R :=
    (mem_inter.mp (mem_sdiff.mp (hloc z hz)).1).1
  let t := (Walk.cons hxa mid).concat hyc.symm
  have ht : t.IsPath := by
    apply Walk.IsPath.concat (hm.cons (fun h => hx (hr _ h)))
    simpa [hxy.symm] using (fun h => hy (hr _ h) : y ∉ mid.support)
  have inc : G \ F ≤ G := sdiff_le
  refine ⟨{ walk := t.mapLe inc, simple := (Walk.isPath_mapLe inc).mpr ht,
            sites := mid.support.toFinset, sites_sub := fun z hz => hr z (List.mem_toFinset.mp hz),
            size := ?_, cover := ?_, surviving := ?_, touches := ?_ }, ?_⟩
  · calc mid.support.toFinset.card ≤ mid.support.length := List.toFinset_card_le _
         _ = mid.length + 1 := mid.length_support
         _ ≤ 40*q + 1 := by omega
  · intro z hz
    rw [Walk.support_mapLe_eq_support] at hz
    simp only [t, Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_cons] at hz
    simpa only [mem_insert, mem_singleton, List.mem_toFinset] using
      (show (z = x ∨ z = y) ∨ z ∈ mid.support by tauto)
  · intro v w h
    exact t.toSubgraph.adj_sub ((Walk.adj_toSubgraph_mapLe inc).mp h)
  · intro v w h
    have he : ((Walk.cons hxa mid).concat hyc.symm).toSubgraph.Adj v w :=
      (Walk.adj_toSubgraph_mapLe inc).mp h
    rw [Walk.concat_eq_append, Walk.toSubgraph_append, Walk.toSubgraph_cons_nil_eq_subgraphOfAdj] at he
    simp only [Walk.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq_iff] at he
    have haR := hr a mid.start_mem_support
    have hcR := hr c mid.end_mem_support
    rcases he with ((hs | hs) | hm) | (hs | hs)
    · exact Or.inr (hs.2 ▸ haR)
    · exact Or.inl (hs.2 ▸ haR)
    · exact Or.inl (hr v (Walk.mem_support_of_adj_toSubgraph hm))
    · exact Or.inl (hs.1 ▸ hcR)
    · exact Or.inr (hs.1 ▸ hcR)
  · exact Finset.disjoint_left.mpr fun _ hz => (mem_sdiff.mp (hloc _ (List.mem_toFinset.mp hz))).2

open Hierarchy (Q K classSize)

open Classical in
/-- Route a tail of the class first. Its union of charged sites is the entire
vertex fault set for the next demand; the edge fault graph never changes. -/
private theorem strands {G F : SimpleGraph V} {U R : Finset V} {P : Finset (Finset V)}
    {n d D : ℕ} (sc : Hierarchy.Scales n) (p : Sampling.Pooled G U P R (Q n) d (K n) D)
    (hF : F.maxDegree ≤ D / 100) : ∀ (m : ℕ), m ≤ classSize n → ∀ (x y : Fin m → V),
      (∀ i, x i ∉ R ∧ y i ∉ R ∧ x i ≠ y i ∧ ∃ B ∈ P, x i ∈ B ∧ y i ∈ B) →
      ∃ s : (i : Fin m) → Strand G F R (40*Q n + 1) (x i) (y i),
        Pairwise fun i j => Disjoint (s i).sites (s j).sites := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ x y _
    exact ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ m ih =>
    intro hm x y hends
    obtain ⟨s, hs⟩ := ih (by omega) (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i => hends i.succ)
    let Z := univ.biUnion fun i => (s i).sites
    have hsize : Z.card ≤ (40*Q n + 1)*classSize n := calc
      _ ≤ m*(40*Q n + 1) := by
        simpa [Z] using univ.card_biUnion_le_card_mul (fun i => (s i).sites) _ (fun i _ => (s i).size)
      _ ≤ classSize n*(40*Q n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := Nat.mul_comm ..
    have hZ : Z.card ≤ K n / 1000 := by
      have h := sc.class_vertices
      rw [Nat.mul_assoc] at h
      omega
    obtain ⟨hx, hy, hxy, B, hB, hxB, hyB⟩ := hends 0
    obtain ⟨a, ha⟩ := strand_avoiding p hF Z hZ hx hy hxy hB hxB hyB
    have hdisj (i : Fin m) : Disjoint a.sites (s i).sites :=
      ha.mono_right (fun w hw => mem_biUnion.mpr ⟨i, mem_univ _, hw⟩)
    refine ⟨Fin.cons a s, pairwise_fin_succ_iff.mpr ?_⟩
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨fun i => (hdisj i).symm, hdisj, hs⟩

open Classical in
omit [Fintype V] in
private theorem strand_supports_disjoint {G F : SimpleGraph V} {R : Finset V} {cost m : ℕ}
    {x y : Fin m → V} (s : (i : Fin m) → Strand G F R cost (x i) (y i))
    (outside : ∀ i, x i ∉ R ∧ y i ∉ R)
    (ends : Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j})
    (sites : Pairwise fun i j => Disjoint (s i).sites (s j).sites) :
    Pairwise fun i j => List.Disjoint (s i).walk.support (s j).walk.support := by
  have h (i) : Disjoint ({x i, y i} : Finset V) R := by
    simp [disjoint_insert_left, (outside i).1, (outside i).2]
  intro i j hij z hi hj
  rcases (s i).cover z hi with ei | ri <;> rcases (s j).cover z hj with ej | rj
  · exact Finset.disjoint_left.mp (ends hij) ei ej
  · exact Finset.disjoint_left.mp (h i) ei ((s j).sites_sub rj)
  · exact Finset.disjoint_left.mp (h j) ej ((s i).sites_sub ri)
  · exact Finset.disjoint_left.mp (sites hij) ri rj

omit [Fintype V] in
private theorem path_neighbors_le_two {G : SimpleGraph V} {x y v w : V} {p : G.Walk x y}
    (hp : p.IsPath) (h : p.toSubgraph.Adj v w) : (p.toSubgraph.neighborSet v).ncard ≤ 2 := by
  have hn := Walk.not_nil_of_adj_toSubgraph h
  obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp (Walk.mem_support_of_adj_toSubgraph h)
  rw [← hi]
  by_cases h0 : i = 0
  · simp [h0, hp.neighborSet_toSubgraph_startpoint hn]
  by_cases he : i = p.length
  · simp [he, hp.neighborSet_toSubgraph_endpoint hn]
  exact (hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 (lt_of_le_of_ne hlen he)).le

open Classical in
/-- At a nonisolated vertex of the union, every incident edge must come from
one and the same path, since distinct paths have disjoint supports. -/
private theorem paths_degree {G : SimpleGraph V} {ι : Type*} {x y : ι → V}
    (p : (i : ι) → G.Walk (x i) (y i)) (hp : ∀ i, (p i).IsPath)
    (sep : Pairwise fun i j => List.Disjoint (p i).support (p j).support) :
    (⨆ i, (p i).toSubgraph.spanningCoe).maxDegree ≤ 2 := by
  classical
  let L := ⨆ i, (p i).toSubgraph.spanningCoe
  apply L.maxDegree_le_of_forall_degree_le
  intro v
  rw [show L.degree v = (L.neighborSet v).ncard by rw [Set.ncard_eq_toFinset_card']; rfl]
  by_cases hv : (L.neighborSet v).Nonempty
  · obtain ⟨w, hw⟩ := hv
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp (show L.Adj v w from hw)
    have hvi := Walk.mem_support_of_adj_toSubgraph (p := p i) hi
    have hsub : L.neighborSet v ⊆ (p i).toSubgraph.neighborSet v := by
      intro u hu
      obtain ⟨j, hj⟩ := SimpleGraph.iSup_adj.mp (show L.Adj v u from hu)
      by_cases he : j = i
      · subst j; exact hj
      · exact False.elim (sep he (Walk.mem_support_of_adj_toSubgraph (p := p j) hj) hvi)
    exact (Set.ncard_le_ncard hsub).trans (path_neighbors_le_two (hp i) hi)
  · simp [Set.not_nonempty_iff_eq_empty.mp hv]

/-- The pooled returns can route any one class of the hierarchy's prescribed
size, in the presence of one fixed graph of edge faults. -/
theorem canRoute_of_pooled {G : SimpleGraph V} {U R : Finset V} {P : Finset (Finset V)}
    {n d D : ℕ} (sc : Hierarchy.Scales n)
    (p : Sampling.Pooled G U P R (Hierarchy.Q n) d (Hierarchy.K n) D) :
    CanRoute G R P D (Hierarchy.classSize n) := by
  classical
  intro F hF m hm x y hends hdisj
  obtain ⟨s, hs⟩ := strands sc p hF m hm x y hends
  have sep := strand_supports_disjoint s (fun i => ⟨(hends i).1, (hends i).2.1⟩) hdisj hs
  refine ⟨{ p := fun i => (s i).walk, simple := fun i => (s i).simple,
            inside := ?_, separate := sep, fresh := ?_, touches := ?_,
            degree := paths_degree (fun i => (s i).walk) (fun i => (s i).simple) sep }⟩
  · intro i z hz
    have h := (s i).cover z hz
    simp only [mem_insert, mem_singleton] at h
    exact or_assoc.mp (h.imp_right (fun hr => (s i).sites_sub hr))
  · exact disjoint_sdiff_self_left.mono_left (iSup_le fun i => (s i).surviving)
  · intro v w h
    obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp h
    exact (s i).touches hi

end EGSolve.Pool
