import Submission.PeelDefs

/-! # Simple cluster chains witnessed by edges of a walk -/

namespace Erdos184Aux.CopyConstruction

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Collapse a walk to a path in the graph on clusters whose edges are the witnessed
crossings of that walk. Equal endpoint clusters give a chain with no jumps. -/
theorem exists_cluster_chain {x y : V} (w : G.Walk x y) {A : Finset V} {t : ℕ}
    (C : Fin t → Finset V) (hs : ∀ z ∈ w.support, z ∈ A)
    (hc : ∀ z ∈ A, ∃ a, z ∈ C a) :
    ∃ (n : ℕ) (c : Fin (n+1) → Fin t), x ∈ C (c 0) ∧ y ∈ C (c (Fin.last n)) ∧
      Function.Injective c ∧ ∀ j : Fin n, ∃ e ∈ w.edgeSet,
        e ∈ cutEdgeFinset G (C (c j.castSucc)) (C (c j.succ)) ∩ A.sym2 := by
  classical
  have hx := hs x w.start_mem_support
  let label (z : V) : Fin t := if h : z ∈ A then (hc z h).choose else (hc x hx).choose
  have hl (z : V) (hz : z ∈ A) : z ∈ C (label z) := by
    simpa only [label, dif_pos hz] using (hc z hz).choose_spec
  let H : SimpleGraph (Fin t) := {
    Adj := fun a b ↦ a ≠ b ∧ ∃ e ∈ w.edgeSet, e ∈ cutEdgeFinset G (C a) (C b) ∩ A.sym2
    symm := by
      constructor
      rintro a b ⟨hne, e, hew, he⟩
      exact ⟨hne.symm, e, hew, cutEdgeFinset_comm G (C a) (C b) ▸ he⟩
    loopless := ⟨fun a h ↦ h.1 rfl⟩ }
  have hvert (k : ℕ) := hs _ (w.getVert_mem_support k)
  have hreach (k : ℕ) (hk : k ≤ w.length) : H.Reachable (label x) (label (w.getVert k)) := by
    induction k with
    | zero => simp only [Walk.getVert_zero]; exact Reachable.rfl
    | succ k ih =>
      have hlt : k < w.length := hk
      apply (ih hlt.le).trans
      by_cases he : label (w.getVert k) = label (w.getVert (k+1))
      · exact he ▸ Reachable.rfl
      apply Adj.reachable (G := H)
      refine ⟨he, s(w.getVert k, w.getVert (k+1)), ?_, mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Walk.adj_toSubgraph_iff_mem_edges.mp (w.toSubgraph_adj_getVert hlt)
      · exact mem_image.mpr ⟨(_, _), G.mk_mem_interedges_iff.mpr
          ⟨hl _ (hvert k), hl _ (hvert (k+1)), w.adj_getVert_succ hlt⟩, rfl⟩
      · exact mk_mem_sym2_iff.mpr ⟨hvert k, hvert (k+1)⟩
  have hxy : H.Reachable (label x) (label y) := by simpa using hreach w.length le_rfl
  obtain ⟨p, hp⟩ := hxy.exists_isPath
  refine ⟨p.length, fun i ↦ p.getVert i.val, ?_, ?_, ?_, ?_⟩
  · simpa using hl x hx
  · simpa using hl y (hs y w.end_mem_support)
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)
  · exact fun j ↦ (p.adj_getVert_succ j.isLt).2

/-- An unordered consecutive pair occurs at most once in an injective chain. -/
theorem jump_injective {α : Type*} {n : ℕ} {c : Fin (n+1) → α} (hc : Function.Injective c) :
    Function.Injective (fun j : Fin n ↦ s(c j.castSucc, c j.succ)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Fin.castSucc_injective _ (hc h₁)
  · have he₁ := congrArg Fin.val (hc h₁)
    have he₂ := congrArg Fin.val (hc h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at he₁ he₂
    omega

end Erdos184Aux.CopyConstruction
