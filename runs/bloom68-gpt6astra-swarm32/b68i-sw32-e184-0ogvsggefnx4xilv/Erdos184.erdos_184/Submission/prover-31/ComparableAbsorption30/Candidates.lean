import Submission.ComparableAbsorption30.Budget

/-!
# Fresh candidate rectangles from a whole-history degree budget

This module supplies the local graph-facing hypotheses of the generic online
insertion engine.  It does not assume that emitted tokens have been forgotten:
the resource mask includes the footprints of the entire creation history.
-/

open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V T : Type*}

/-- A function on four vertices is literally the length-three template given by
its four values.  This lets the lemma apply to any peer's path metadata. -/
theorem path_eq_length3Path (p : Fin (3 + 1) → V) :
    p = length3Path (p 0) (p 1) (p 2) (p 3) := by
  funext i
  fin_cases i <;> rfl

/-- The middle source key of an actual length-three path. -/
def middleKey (p : Fin (3 + 1) → V) : Sym2 V := s(p 1, p 2)

@[simp] theorem middleKey_length3Path (a u v b : V) :
    middleKey (length3Path a u v b) = s(u, v) := rfl

variable [DecidableEq V]

open Classical in
/-- From immutable source keys and physical ownership, every owner's total
consumption in the current run is bounded by its degree in the source graph. -/
theorem path_history_bank_budget [Fintype V]
    (F : SimpleGraph V) (N : V → Finset V) (created : Finset T)
    (p : T → Fin (3 + 1) → V) (prior : Finset (Sym2 V))
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hmid : ∀ t ∈ created, F.Adj (p t 1) (p t 2))
    (hleft : ∀ t ∈ created, p t 0 ∈ N (p t 1))
    (hright : ∀ t ∈ created, p t 3 ∈ N (p t 2))
    (hinj : Set.InjOn (fun t => middleKey (p t)) (created : Set T)) (v : V) :
    ((prior ∪ created.biUnion (fun t => pathEdges (p t))) ∩
      neighborBank v (N v)).card ≤
      (prior ∩ neighborBank v (N v)).card + F.degree v := by
  apply used_bank_card_le F created (fun t => middleKey (p t))
    (fun t => pathEdges (p t)) (neighborBank v (N v)) prior v
  · intro t ht
    exact F.mem_edgeFinset.mpr (hmid t ht)
  · exact hinj
  · intro t ht
    conv_lhs => rw [path_eq_length3Path (p t)]
    exact length3Path_bank_charge N F.edgeFinset howned hF (hmid t ht).ne
      (hleft t ht) (hright t ht) (F.mem_edgeFinset.mpr (hmid t ht)) v

open Classical in
/-- The exact middle-edge intersection is independent of path orientations at
its outer endpoints, and needs only the physical bank disjointness. -/
theorem path_history_middle_inter [Fintype V]
    (F : SimpleGraph V) (N : V → Finset V) (created : Finset T)
    (p : T → Fin (3 + 1) → V)
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hmid : ∀ t ∈ created, F.Adj (p t 1) (p t 2))
    (hleft : ∀ t ∈ created, p t 0 ∈ N (p t 1))
    (hright : ∀ t ∈ created, p t 3 ∈ N (p t 2)) :
    ∀ t ∈ created, pathEdges (p t) ∩ F.edgeFinset = {middleKey (p t)} := by
  intro t ht
  conv_lhs => rw [path_eq_length3Path (p t)]
  exact (length3Path_edges_inter_sources (hleft t ht) (hright t ht)
    (F.mem_edgeFinset.mpr (hmid t ht)) (howned (hmid t ht).ne)
    (Finset.disjoint_union_right.mpr ⟨hF _, hF _⟩)).2.1

open Classical in
/-- Every internal label appears at most as often as the source graph's degree.
This includes all emitted paths, not just those still stored. -/
theorem path_history_label_budget [Fintype V]
    (F : SimpleGraph V) (created : Finset T) (p : T → Fin (3 + 1) → V)
    (hmid : ∀ t ∈ created, F.Adj (p t 1) (p t 2))
    (hinj : Set.InjOn (fun t => middleKey (p t)) (created : Set T)) (v : V) :
    (created.filter (fun t => v ∈ pathInternalVertices (p t))).card ≤ F.degree v := by
  apply label_count_le_degree F created (fun t => middleKey (p t))
    (fun t => pathInternalVertices (p t)) (fun t ht => F.mem_edgeFinset.mpr (hmid t ht)) hinj
  intro t _ v hv
  rw [path_eq_length3Path (p t), length3Path_internalVertices] at hv
  simpa only [middleKey, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] using hv

open Classical in
/-- Exact-size candidate lists in the original vertex type.  The lists may
intersect each other and any old internal/terminal roles.  The only forbidden
vertices are the two internal vertices of the path being inserted. -/
theorem exists_candidate_lists [Fintype V]
    (G F : SimpleGraph V) (N : V → Finset V) (created : Finset T)
    (p : T → Fin (3 + 1) → V) (prior : Finset (Sym2 V)) (r : ℕ)
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hN : ∀ u a, a ∈ N u → G.Adj u a)
    (hmid : ∀ t ∈ created, F.Adj (p t 1) (p t 2))
    (hleft : ∀ t ∈ created, p t 0 ∈ N (p t 1))
    (hright : ∀ t ∈ created, p t 3 ∈ N (p t 2))
    (hinj : Set.InjOn (fun t => middleKey (p t)) (created : Set T))
    {u v : V}
    (hu : r + ((prior ∩ neighborBank u (N u)).card + F.degree u) + 2 ≤ (N u).card)
    (hv : r + ((prior ∩ neighborBank v (N v)).card + F.degree v) + 2 ≤ (N v).card) :
    ∃ A B : Finset V,
      A ⊆ N u ∧ B ⊆ N v ∧ A.card = r ∧ B.card = r ∧
      (∀ a ∈ A, G.Adj u a) ∧ (∀ b ∈ B, G.Adj v b) ∧
      Disjoint (neighborBank u A) (prior ∪ created.biUnion (fun t => pathEdges (p t))) ∧
      Disjoint (neighborBank v B) (prior ∪ created.biUnion (fun t => pathEdges (p t))) ∧
      Disjoint A {u, v} ∧ Disjoint B {u, v} := by
  have hforbid : ({u, v} : Finset V).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hbudget := path_history_bank_budget F N created p prior howned hF hmid hleft hright hinj
  obtain ⟨A, hAu, hAc, hAa, hAf, hAi⟩ := exists_freshNeighbor_list G (hN u)
    (hbudget u) (forbidden := ({u, v} : Finset V)) (r := r) (by omega)
  obtain ⟨B, hBv, hBc, hBa, hBf, hBi⟩ := exists_freshNeighbor_list G (hN v)
    (hbudget v) (forbidden := ({u, v} : Finset V)) (r := r) (by omega)
  exact ⟨A, B, hAu, hBv, hAc, hBc, hAa, hBa, hAf, hBf, hAi, hBi⟩

open Classical in
/-- Any nonloop admissible pair yields a new simple length-three path with an
entirely fresh physical footprint.  The dense-clearing engine chooses this pair;
there is no requirement that all candidate pairs be unused auxiliary keys. -/
theorem candidate_path_is_fresh [Fintype V]
    (G F : SimpleGraph V) (hFG : F ≤ G) (N : V → Finset V)
    (created : Finset T) (p : T → Fin (3 + 1) → V) (prior : Finset (Sym2 V))
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hprior : Disjoint F.edgeFinset prior)
    (hmid : ∀ t ∈ created, F.Adj (p t 1) (p t 2))
    (hleft : ∀ t ∈ created, p t 0 ∈ N (p t 1))
    (hright : ∀ t ∈ created, p t 3 ∈ N (p t 2))
    {u v : V} (huv : F.Adj u v)
    (hnew : s(u, v) ∉ created.image (fun t => middleKey (p t)))
    {A B : Finset V}
    (hAadj : ∀ a ∈ A, G.Adj u a) (hBadj : ∀ b ∈ B, G.Adj v b)
    (hAfresh : Disjoint (neighborBank u A) (prior ∪ created.biUnion (fun t => pathEdges (p t))))
    (hBfresh : Disjoint (neighborBank v B) (prior ∪ created.biUnion (fun t => pathEdges (p t))))
    (hAavoid : Disjoint A {u, v}) (hBavoid : Disjoint B {u, v})
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : a ≠ b) :
    Function.Injective (length3Path a u v b) ∧
      (∀ i : Fin 3, G.Adj (length3Path a u v b i.castSucc)
        (length3Path a u v b i.succ)) ∧
      Disjoint (pathEdges (length3Path a u v b))
        (prior ∪ created.biUnion (fun t => pathEdges (p t))) := by
  have hain : a ∉ ({u, v} : Finset V) := Finset.disjoint_left.mp hAavoid ha
  have hbin : b ∉ ({u, v} : Finset V) := Finset.disjoint_left.mp hBavoid hb
  have hmfresh := fresh_middle_of_not_created created (fun t => middleKey (p t))
    (fun t => pathEdges (p t)) F.edgeFinset prior hprior
    (path_history_middle_inter F N created p howned hF hmid hleft hright)
    (F.mem_edgeFinset.mpr huv) hnew
  refine ⟨length3Path_injective_of_adj G (hFG huv) hab hain hbin,
    length3Path_adjacent G (hAadj a ha).symm (hFG huv) (hBadj b hb), ?_⟩
  apply length3Path_edges_disjoint_used
  · exact Finset.disjoint_left.mp hAfresh (mem_neighborBank.mpr ha)
  · exact hmfresh
  · exact Finset.disjoint_left.mp hBfresh (mem_neighborBank.mpr hb)

end ComparableAbsorption30
