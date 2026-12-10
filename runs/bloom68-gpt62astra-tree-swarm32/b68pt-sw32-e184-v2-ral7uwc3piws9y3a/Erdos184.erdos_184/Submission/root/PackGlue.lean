import Submission.Basic

/-! Additive graph predicates can be glued across finite cycle packings. -/

namespace EG184
open SimpleGraph
section
variable {V : Type*} {ι : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Join a finite family of pairwise edge-disjoint graphs. -/
theorem finite_sup_additive (P : SimpleGraph V → ℕ → Prop) (h0 : P ⊥ 0)
    (hadd : ∀ {F H : SimpleGraph V} {k l : ℕ}, Disjoint F H → P F k → P H l → P (F ⊔ H) (k+l))
    (F : ι → SimpleGraph V) (b : ι → ℕ) (s : Finset ι)
    (hd : Set.Pairwise (↑s : Set ι) (fun i j ↦ Disjoint (F i) (F j))) (hb : ∀ i ∈ s, P (F i) (b i)) :
    P (s.sup F) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    have hdisj : Disjoint (F i) (s.sup F) := by
      rw [Finset.sup_eq_iSup, disjoint_iSup₂_iff]
      exact fun j hj ↦ hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    exact hadd hdisj (hb i (Finset.mem_insert_self i s)) (ih (hd.mono (Finset.coe_subset.mpr (Finset.subset_insert i s))) (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)))

/-- Supply the two additive algebra lemmas and a witness of each routed cycle's unit cost. -/
theorem routed_cycles_additive [Fintype ι] (P : SimpleGraph V → ℕ → Prop) (h0 : P ⊥ 0)
    (hadd : ∀ {F H : SimpleGraph V} {k l : ℕ}, Disjoint F H → P F k → P H l → P (F ⊔ H) (k+l))
    (x : ι → V) (p : ∀ i, G.Walk (x i) (x i))
    (hp : ∀ i, P (p i).toSubgraph.spanningCoe 1)
    (hd : Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet))
    (hr : P (G.deleteEdges (⋃ i, (p i).edgeSet)) k) : P G (Fintype.card ι + k) := by
  classical
  let F (i : ι) := (p i).toSubgraph.spanningCoe
  let M := Finset.univ.sup F
  have hM : M ≤ G := Finset.sup_le (fun i _ ↦ (p i).toSubgraph.spanningCoe_le)
  have hmE : M.edgeSet = ⋃ i, (p i).edgeSet := by
    simp [M, F, Finset.sup_eq_iSup, edgeSet_iSup, Walk.edgeSet_toSubgraph]
  have hPC : P M (Fintype.card ι) := by
    simpa [M] using finite_sup_additive P h0 @hadd F (fun _ ↦ 1) Finset.univ
      (fun {i} _ {j} _ h ↦ disjoint_edgeSet.mp (by simpa [F, Walk.edgeSet_toSubgraph] using hd h)) (fun i _ ↦ hp i)
  rw [← hmE, deleteEdges_edgeSet] at hr
  simpa [sup_sdiff_cancel_right hM] using hadd disjoint_sdiff_self_right hPC hr

theorem covered_finset_sup [Fintype V] (F : ι → SimpleGraph V) (b : ι → ℕ) (s : Finset ι)
    (hd : Set.Pairwise (↑s : Set ι) (fun i j ↦ Disjoint (F i) (F j)))
    (hb : ∀ i ∈ s, Covered (F i) (b i)) : Covered (s.sup F) (∑ i ∈ s, b i) :=
  finite_sup_additive _ covered_bot (fun h ha hb ↦ ha.sup hb h) F b s hd hb

theorem covered_of_routed_cycles [Fintype V] [Fintype ι]
    (x : ι → V) (p : ∀ i, G.Walk (x i) (x i))
    (hp : ∀ i, (p i).IsCycle) (hd : Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet))
    (hr : Covered (G.deleteEdges (⋃ i, (p i).edgeSet)) k) : Covered G (Fintype.card ι + k) :=
  routed_cycles_additive _ covered_bot (fun h ha hb ↦ ha.sup hb h) x p
    (fun i ↦ covered_walk_cycle (hp i)) hd hr

end
end EG184
