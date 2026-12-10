import Submission.CFSClosure21.Basic

/-!
# Simultaneous reservoir connectors

A robust router is applied greedily. Only the at-most-four previously used
reservoir neighbors of the current endpoints need to be forbidden; all other
conflicts are among reservoir-internal edges.
-/

open SimpleGraph
open scoped BigOperators

namespace CFSClosure21

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable {ι : Type*} [Fintype ι] {U : Finset V} {L : ℕ} {a b : ι → V}

/-- All original edges in a finite connector family. -/
def usedEdges (p : ∀ i, UPath G U L (a i) (b i)) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i ↦ pathEdges (p i).walk)

/-- All previously used neighbors of a specified vertex. -/
def usedNeighbors (p : ∀ i, UPath G U L (a i) (b i)) (v : V) : Finset V :=
  Finset.univ.biUnion (fun i ↦ pathNeighbors (p i).walk v)

/-- The used edges having both endpoints in the reservoir. -/
def internalUsed (p : ∀ i, UPath G U L (a i) (b i)) : Finset (Sym2 V) :=
  (usedEdges p).filter (fun e ↦ e.toFinset ⊆ U)

@[simp]
theorem mem_usedEdges (p : ∀ i, UPath G U L (a i) (b i)) (e : Sym2 V) :
    e ∈ usedEdges p ↔ ∃ i, e ∈ (p i).walk.edges := by
  simp [usedEdges]

@[simp]
theorem mem_usedNeighbors (p : ∀ i, UPath G U L (a i) (b i)) (v w : V) :
    w ∈ usedNeighbors p v ↔ ∃ i, s(v, w) ∈ (p i).walk.edges := by
  simp [usedNeighbors]

@[simp]
theorem mem_internalUsed (p : ∀ i, UPath G U L (a i) (b i)) (v w : V) :
    s(v, w) ∈ internalUsed p ↔
      (∃ i, s(v, w) ∈ (p i).walk.edges) ∧ v ∈ U ∧ w ∈ U := by
  simp only [internalUsed, Finset.mem_filter, mem_usedEdges, Sym2.toFinset_mk_eq,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem usedNeighbors_subset (p : ∀ i, UPath G U L (a i) (b i))
    {v : V} (hv : v ∉ U) : usedNeighbors p v ⊆ U := by
  intro w hw
  obtain ⟨i, hi⟩ := (mem_usedNeighbors p v w).mp hw
  exact ((p i).touches v w hi).resolve_left hv

theorem card_usedNeighbors_le (p : ∀ i, UPath G U L (a i) (b i))
    {v : V} (hv : v ∉ U) :
    (usedNeighbors p v).card ≤
      ∑ i, ((if a i = v then 1 else 0) + (if b i = v then 1 else 0)) := by
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum (fun i _ ↦ card_pathNeighbors_le_endpoints (p i) hv)

theorem card_usedEdges_le (p : ∀ i, UPath G U L (a i) (b i)) :
    (usedEdges p).card ≤ Fintype.card ι * L := by
  calc
    _ ≤ ∑ i, (pathEdges (p i).walk).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, L := by
      apply Finset.sum_le_sum
      intro i _
      exact (List.toFinset_card_le _).trans (by simpa using (p i).length_le)
    _ = _ := by simp

theorem card_internalUsed_le (p : ∀ i, UPath G U L (a i) (b i)) :
    (internalUsed p).card ≤ Fintype.card ι * L :=
  (Finset.card_filter_le ..).trans (card_usedEdges_le p)

theorem internalUsed_subset [Fintype V] [DecidableRel G.Adj]
    (p : ∀ i, UPath G U L (a i) (b i)) : internalUsed p ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨i, hi⟩ := (mem_usedEdges p e).mp (Finset.mem_filter.mp he).1
  exact G.mem_edgeFinset.mpr ((p i).walk.edges_subset_edgeSet hi)

/-- A new path avoids all old edges if it avoids internal used edges and the
used reservoir neighbors of its outside endpoints. -/
theorem disjoint_usedEdges_of_avoid (p : ∀ i, UPath G U L (a i) (b i))
    {x y : V} (hx : x ∉ U) (hy : y ∉ U) (q : UPath G U L x y)
    (hW : ∀ z ∈ q.walk.support, z ≠ x → z ≠ y →
      z ∉ usedNeighbors p x ∪ usedNeighbors p y)
    (hE : Disjoint (pathEdges q.walk) (internalUsed p)) :
    Disjoint (pathEdges q.walk) (usedEdges p) := by
  apply Finset.disjoint_left.mpr
  intro e heq hep
  induction e using Sym2.ind with
  | _ v w =>
    have hq := (mem_pathEdges q.walk _).mp heq
    obtain ⟨i, hi⟩ := (mem_usedEdges p _).mp hep
    have hboth : v ∈ U → w ∈ U → False := by
      intro hv hw
      apply Finset.disjoint_left.mp hE heq
      exact (mem_internalUsed p v w).mpr ⟨⟨i, hi⟩, hv, hw⟩
    have hcase (z z' : V) (hz : z ∉ U) (hz' : z' ∈ U)
        (heq' : s(z, z') ∈ q.walk.edges) (hep' : s(z, z') ∈ (p i).walk.edges) : False := by
      have hend : z = x ∨ z = y := by
        by_contra! hn
        exact hz (q.internal z (q.walk.fst_mem_support_of_mem_edges heq') hn.1 hn.2)
      have hz'W : z' ∈ usedNeighbors p x ∪ usedNeighbors p y := by
        rcases hend with hzx | hzy
        · exact Finset.mem_union_left _ ((mem_usedNeighbors p x z').mpr
            ⟨i, by simpa only [hzx] using hep'⟩)
        · exact Finset.mem_union_right _ ((mem_usedNeighbors p y z').mpr
            ⟨i, by simpa only [hzy] using hep'⟩)
      exact hW z' (q.walk.snd_mem_support_of_mem_edges heq')
        (fun h ↦ hx (h ▸ hz')) (fun h ↦ hy (h ▸ hz')) hz'W
    rcases q.touches v w hq with hv | hw
    · apply hcase w v (fun hw ↦ hboth hv hw) hv
      · simpa only [Sym2.eq_swap] using hq
      · simpa only [Sym2.eq_swap] using hi
    · exact hcase v w (fun hv ↦ hboth hv hw) hw hq hi


/-- A robust router supplies an edge-disjoint connector for every prescribed
pair when each vertex is an endpoint at most twice. -/
theorem exists_pairwise_routes [Fintype V] [DecidableRel G.Adj]
    {B : ℕ} (ha : ∀ i, a i ∉ U) (hb : ∀ i, b i ∉ U)
    (hab : ∀ i, a i ≠ b i)
    (hend : ∀ v, (∑ i, ((if a i = v then 1 else 0) +
      (if b i = v then 1 else 0))) ≤ 2)
    (hbudget : Fintype.card ι * L ≤ B) (hrouter : Router (G := G) U L B) :
    ∃ p : ∀ i, UPath G U L (a i) (b i),
      Pairwise (fun i j ↦ Disjoint (pathEdges (p i).walk) (pathEdges (p j).walk)) := by
  classical
  have hpartial : ∀ S : Finset ι,
      ∃ p : ∀ i : S, UPath G U L (a i) (b i),
        Pairwise (fun i j ↦ Disjoint (pathEdges (p i).walk) (pathEdges (p j).walk)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun i ↦ False.elim (Finset.notMem_empty _ i.property), ?_⟩
      intro i
      exact False.elim (Finset.notMem_empty _ i.property)
    | @insert i S hi ih =>
      obtain ⟨p, hp⟩ := ih
      have hendS (v : V) : (∑ j : S, ((if a j = v then 1 else 0) +
          (if b j = v then 1 else 0))) ≤ 2 := by
        rw [Finset.sum_coe_sort S (fun j ↦
          (if a j = v then 1 else 0) + (if b j = v then 1 else 0))]
        exact (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans (hend v)
      let W := usedNeighbors p (a i) ∪ usedNeighbors p (b i)
      let E := internalUsed p
      have hWU : W ⊆ U := Finset.union_subset
        (usedNeighbors_subset p (ha i)) (usedNeighbors_subset p (hb i))
      have hWcard : W.card ≤ 4 := by
        have hx := (card_usedNeighbors_le p (ha i)).trans (hendS (a i))
        have hy := (card_usedNeighbors_le p (hb i)).trans (hendS (b i))
        exact (Finset.card_union_le _ _).trans (by omega)
      have hEU : ∀ e ∈ E, e.toFinset ⊆ U := by
        intro e he
        exact (Finset.mem_filter.mp he).2
      have hEcard : E.card ≤ B := by
        exact (card_internalUsed_le p).trans
          ((Nat.mul_le_mul_right L (Fintype.card_subtype_le (· ∈ S))).trans hbudget)
      obtain ⟨r, hrW, hrE⟩ := hrouter (a i) (b i) (ha i) (hb i) (hab i)
        W E hWU hWcard (internalUsed_subset p) hEU hEcard
      have hrused : Disjoint (pathEdges r.walk) (usedEdges p) :=
        disjoint_usedEdges_of_avoid p (ha i) (hb i) r hrW hrE
      let q : ∀ j : ↥(insert i S), UPath G U L (a j) (b j) := fun j ↦
        if hj : j.val = i then by simpa only [hj] using r
        else p ⟨j, (Finset.mem_insert.mp j.property).resolve_left hj⟩
      refine ⟨q, ?_⟩
      rintro ⟨j, hj⟩ ⟨k, hk⟩ hjk
      by_cases hji : j = i
      · by_cases hki : k = i
        · exact False.elim (hjk (Subtype.ext (hji.trans hki.symm)))
        · subst j
          simp only [q, dif_pos rfl, dif_neg hki]
          apply hrused.mono_right
          intro e he
          exact (mem_usedEdges p e).mpr
            ⟨⟨k, (Finset.mem_insert.mp hk).resolve_left hki⟩, (mem_pathEdges _ _).mp he⟩
      · by_cases hki : k = i
        · subst k
          simp only [q, dif_pos rfl, dif_neg hji]
          apply Disjoint.symm
          apply hrused.mono_right
          intro e he
          exact (mem_usedEdges p e).mpr
            ⟨⟨j, (Finset.mem_insert.mp hj).resolve_left hji⟩, (mem_pathEdges _ _).mp he⟩
        · simp only [q, dif_neg hji, dif_neg hki]
          apply hp
          intro heq
          apply hjk
          exact Subtype.ext (congrArg (fun z : S ↦ z.val) heq)
  obtain ⟨p, hp⟩ := hpartial Finset.univ
  refine ⟨fun i ↦ p ⟨i, Finset.mem_univ i⟩, ?_⟩
  intro i j hij
  apply hp
  intro heq
  exact hij (congrArg Subtype.val heq)


end CFSClosure21
