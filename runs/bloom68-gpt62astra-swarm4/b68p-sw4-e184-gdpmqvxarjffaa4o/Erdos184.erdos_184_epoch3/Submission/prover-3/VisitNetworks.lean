import Submission.VisitDef

/-! # Joining visit networks along allocated bridges -/

namespace Erdos184

open SimpleGraph

variable {V K : Type*} {G : SimpleGraph V} {cl : V → K} {col : V → Cell}
  {n : ℕ} {F : MonoFamily G col n} {W : FamilyWord F cl}

/-- A bridge changes cluster, preserves the prescribed half, and changes index,
regardless of which way its unordered edge is traversed. -/
private theorem jump_edge_type (B : FamilyBridge F W) (i : Fin n) (j : Fin (W i).len)
    {x y : V} (he : (B i j).edge = s(x,y)) :
    cl x ≠ cl y ∧ (col x).1 = !(col (F.p i).src).1 ∧
      (col y).1 = !(col (F.p i).src).1 ∧ (col x).2 ≠ (col y).2 := by
  have hcl : cl (B i j).u ≠ cl (B i j).v := by
    rw [(B i j).cu, (B i j).cv]
    exact (W i).inj.ne (ne_of_lt j.castSucc_lt_succ)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hcl, (B i j).hu, (B i j).hv, (B i j).diff⟩
  · exact ⟨hcl.symm, (B i j).hv, (B i j).hu, (B i j).diff.symm⟩

/-- The start proxy reaches the exit of each visit, crossing a bridge between
successive visits. This also covers a single visit with no bridges. -/
private theorem reach_along_word (B : FamilyBridge F W) (proxy : Fin n × Bool → V)
    (i : Fin n) (R : SimpleGraph V)
    (hvisit : ∀ k, R.Reachable (entry B proxy ⟨i,k⟩) (exitPt B proxy ⟨i,k⟩))
    (hjump : ∀ j, R.Adj (B i j).u (B i j).v) :
    R.Reachable (proxy (i,false)) (proxy (i,true)) := by
  have reached (k : Fin ((W i).len + 1)) :
      R.Reachable (proxy (i,false)) (exitPt B proxy ⟨i,k⟩) := by
    induction k using Fin.induction with
    | zero => simpa only [entry_first] using hvisit 0
    | succ j ih =>
      have h := hvisit j.succ
      rw [exit_castSucc] at ih
      rw [entry_succ] at h
      exact (ih.trans (hjump j).reachable).trans h
  simpa only [exit_last] using reached (Fin.last _)

/-- Assemble the visit networks and the single-edge jump graphs for each path.
Distinct paths have disjoint networks: visits are pairwise disjoint, bridges
have distinct unordered edges, and no bridge is intracluster. -/
theorem visit_networks (G : SimpleGraph V) (cl : V → K) (col : V → Cell) {n : ℕ}
    (F : MonoFamily G col n) (W : FamilyWord F cl) (B : FamilyBridge F W)
    (proxy : Fin n × Bool → V)
    (hedgeInj : Function.Injective fun ij : Jump W ↦ (B ij.1 ij.2).edge)
    (T : Visit W → SimpleGraph V) (hTle : ∀ z, T z ≤ G)
    (hTdisj : Pairwise fun z z' ↦ Disjoint (T z) (T z'))
    (hTtype : ∀ z x y, (T z).Adj x y → cl x = cl y ∧ (col x).1 = !(col (F.p z.1).src).1 ∧
      (col y).1 = !(col (F.p z.1).src).1 ∧ (col x).2 ≠ (col y).2)
    (hTreach : ∀ z, (T z).Reachable (entry B proxy z) (exitPt B proxy z)) :
    ∃ R : Fin n → SimpleGraph V, (∀ i, R i ≤ G) ∧ (Pairwise fun i i' ↦ Disjoint (R i) (R i')) ∧
      (∀ i x y, (R i).Adj x y → (col x).1 = !(col (F.p i).src).1 ∧
        (col y).1 = !(col (F.p i).src).1 ∧ (col x).2 ≠ (col y).2) ∧
      ∀ i, (R i).Reachable (proxy (i,false)) (proxy (i,true)) := by
  let R (i : Fin n) : SimpleGraph V :=
    (⨆ k, T ⟨i,k⟩) ⊔ ⨆ j, edge (B i j).u (B i j).v
  have source (i : Fin n) {x y : V} (ha : (R i).Adj x y) :
      (∃ k, (T ⟨i,k⟩).Adj x y) ∨ ∃ j, (B i j).edge = s(x,y) := by
    simp only [R, sup_adj, iSup_adj] at ha
    rcases ha with hv | ⟨j,hj⟩
    · exact .inl hv
    · exact .inr ⟨j, ((adj_edge _ _).mp hj).1⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro i
    exact sup_le (iSup_le fun k ↦ hTle ⟨i,k⟩)
      (iSup_le fun j ↦ (edge_le_iff G).mpr (.inr (B i j).adj))
  · intro i i' hii
    apply SimpleGraph.disjoint_left.mpr
    intro x y hi hi'
    rcases source i hi with ⟨k,hk⟩ | ⟨j,hj⟩ <;> rcases source i' hi' with ⟨k',hk'⟩ | ⟨j',hj'⟩
    · have hz : (⟨i,k⟩ : Visit W) ≠ ⟨i',k'⟩ := fun h ↦ hii (congrArg Sigma.fst h)
      exact SimpleGraph.disjoint_left.mp (hTdisj hz) x y hk hk'
    · exact (jump_edge_type B i' j' hj').1 (hTtype _ _ _ hk).1
    · exact (jump_edge_type B i j hj).1 (hTtype _ _ _ hk').1
    · have h : (⟨i,j⟩ : Jump W) = ⟨i',j'⟩ := hedgeInj (hj.trans hj'.symm)
      exact hii (congrArg Sigma.fst h)
  · intro i x y ha
    rcases source i ha with ⟨k,hk⟩ | ⟨j,hj⟩
    · exact (hTtype ⟨i,k⟩ x y hk).2
    · exact (jump_edge_type B i j hj).2
  · intro i
    apply reach_along_word B proxy i (R i)
    · intro k
      exact Reachable.mono ((le_iSup (fun k ↦ T ⟨i,k⟩) k).trans le_sup_left) (hTreach ⟨i,k⟩)
    · intro j
      simp only [R, sup_adj, iSup_adj]
      exact .inr ⟨j, (adj_edge _ _).mpr ⟨rfl, (B i j).adj.ne⟩⟩

end Erdos184
