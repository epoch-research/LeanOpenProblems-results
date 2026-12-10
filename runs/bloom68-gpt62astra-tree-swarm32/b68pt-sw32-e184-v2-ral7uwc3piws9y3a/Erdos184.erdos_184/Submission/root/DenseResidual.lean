import Submission.DenseIface

/-! # Cost of the edges left over after a main-path packing. -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Edges on a prescribed set, with the remaining vertices retained as isolates. -/
theorem between_self_eq_mapped_induce (H : SimpleGraph V) (s : Set V) :
    H.between s s = (H.induce s).map (Function.Embedding.subtype s) := by
  ext x y
  rw [SimpleGraph.between_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨hxy,hmem⟩
    rcases or_self_iff.mp hmem with ⟨hx,hy⟩
    exact ⟨⟨_,hx⟩, ⟨_,hy⟩, hxy, rfl, rfl⟩
  · rintro ⟨x,y,hxy,rfl,rfl⟩
    exact ⟨hxy, Or.inl ⟨x.property,y.property⟩⟩

/-- A graph colored with `t` colors divides into at most `t` bipartite graphs, all on `V`. -/
theorem colored_additive {t : ℕ} (H : SimpleGraph V) (col : V → Fin t)
    (hcol : ∀ {x y}, H.Adj x y → col x ≠ col y)
    (P : SimpleGraph V → ℕ → Prop) (h0 : P ⊥ 0)
    (hadd : ∀ {F T : SimpleGraph V} {k l}, Disjoint F T → P F k → P T l → P (F ⊔ T) (k+l))
    {b : ℕ} (hb : ∀ (F : SimpleGraph V) (s : Set V),
      (∀ {x y}, F.Adj x y → (x ∈ s ↔ y ∉ s)) → P F b) : P H (t*b) := by
  classical
  let F (i : Fin t) := H.between {v | col v = i} {v | i < col v}
  have hFb (i : Fin t) : P (F i) b := by
    apply hb _ {v | col v = i}
    intro x y h
    rcases h.2 with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact iff_of_true hx (ne_of_gt hy)
    · exact iff_of_false (ne_of_gt hx) (not_not_intro hy)
  have hd (i j : Fin t) (h : i ≠ j) : Disjoint (F i) (F j) := by
    rw [SimpleGraph.disjoint_left]
    intro x y hixy hjxy
    obtain ⟨-, hixy⟩ := hixy
    obtain ⟨-, hjxy⟩ := hjxy
    change (col x = i ∧ i < col y) ∨ (i < col x ∧ col y = i) at hixy
    change (col x = j ∧ j < col y) ∨ (j < col x ∧ col y = j) at hjxy
    grind
  have hcost (s : Finset (Fin t)) : P (s.sup F) (s.card*b) := by
    induction s using Finset.induction with
    | empty => simpa using h0
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.sup_insert, Nat.add_one_mul, Nat.add_comm]
      apply hadd _ (hFb i) ih
      rw [Finset.sup_eq_iSup, disjoint_iSup₂_iff]
      exact fun j hj ↦ hd i j (fun h ↦ hi (h ▸ hj))
  have hu : (Finset.univ : Finset (Fin t)).sup F = H := by
    ext x y
    rw [Finset.sup_eq_iSup]
    simp only [Finset.mem_univ, ciSup_pos, iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hxy
      rcases lt_or_gt_of_ne (hcol hxy) with h|h
      · exact ⟨col x, hxy, Or.inl ⟨rfl,h⟩⟩
      · exact ⟨col y, hxy, Or.inr ⟨h,rfl⟩⟩
  simpa [hu] using hcost Finset.univ

/-- Pulling the few uncovered monochrome edges out of the residual leaves a six-colorable graph
and edges supported on the exceptional set. -/
theorem residual_additive (G : SimpleGraph V) (bad : Finset V) (col : V → Fin 5) {n : ℕ}
    (C : MainCycles G bad col n) (P : SimpleGraph V → ℕ → Prop) (h0 : P ⊥ 0)
    (hadd : ∀ {F T : SimpleGraph V} {k l}, Disjoint F T → P F k → P T l → P (F ⊔ T) (k+l))
    (hedge : ∀ (F : SimpleGraph V) (d:ℕ), F.edgeFinset.card ≤ d → P F d) {small bip : ℕ}
    (hsmall : ∀ F : SimpleGraph V, P (F.between (↑bad : Set V) bad) small)
    (hbip : ∀ (F : SimpleGraph V) (s : Set V),
      (∀ {x y}, F.Adj x y → (x ∈ s ↔ y ∉ s)) → P F bip) :
    P (G.deleteEdges (⋃ j, (C.cyc j).edgeSet)) (2 * Fintype.card V + (small + 6 * bip)) := by
  classical
  let R := G.deleteEdges (⋃ j, (C.cyc j).edgeSet)
  let M := mainGraph R bad col
  have hm : M ≤ R := main_le ..
  have hmEdge : M.edgeFinset = (mainGraph G bad col).edgeFinset \
      (Finset.univ.biUnion fun j : Fin n ↦ (C.cyc j).edges.toFinset) := by
    ext e
    induction e using Sym2.ind with | h x y => ?_
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion,
      Finset.mem_univ, true_and, List.mem_toFinset]
    simp only [M,R,mainGraph, deleteEdges_adj,Set.mem_iUnion, Walk.mem_edgeSet]
    tauto
  have hM : P M (2 * Fintype.card V) := hedge _ _ (by rw [hmEdge]; exact C.missing)
  let T := R \ M
  let S := T.between (↑bad : Set V) (↑bad : Set V)
  have hs : S ≤ T := between_le
  let H := T \ S
  let c6 (v:V) : Fin 6 := if v ∈ bad then Fin.last 5 else (col v).castSucc
  have hcol {x y} (h : H.Adj x y) : c6 x ≠ c6 y := by
    obtain ⟨ht, hns⟩ := h
    obtain ⟨hr, hnm⟩ := ht
    change ¬(R.Adj x y ∧ x ∉ bad ∧ y ∉ bad ∧ col x=col y) at hnm
    change ¬(T.Adj x y ∧ ((x ∈ bad ∧ y ∈ bad) ∨ (x ∈ bad ∧ y ∈ bad))) at hns
    by_cases hx : x ∈ bad <;> by_cases hy : y ∈ bad <;> simp only [c6, hx, hy, if_true, if_false]
    · exact (hns ⟨⟨hr,hnm⟩, Or.inl ⟨hx,hy⟩⟩).elim
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · intro he
      exact hnm ⟨hr,hx,hy,Fin.castSucc_inj.mp he⟩
  have hH : P H (6*bip) := colored_additive H c6 hcol P h0 @hadd hbip
  have hT : P T (small+6*bip) := by
    have hsum : S ⊔ H = T := sup_sdiff_cancel_right hs
    rw [← hsum]
    exact hadd disjoint_sdiff_self_right (hsmall T) hH
  have hsum : M ⊔ T = R := sup_sdiff_cancel_right hm
  change P R _
  rw [← hsum]
  exact hadd disjoint_sdiff_self_right hM hT

end EG184
