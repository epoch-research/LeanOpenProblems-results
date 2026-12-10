import Submission.ApexGraph
import Submission.Incidence

/-! # Structural properties of the apex subdivision step -/

open SimpleGraph
namespace Erdos571

/-- Relabel a finite bipartite graph as a bipartite relation on a pair of
finite intervals, preserving the whole graph, not only its edge support. -/
theorem exists_bipartite_presentation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsBipartite) (hedge : ∃ u v, G.Adj u v) :
    ∃ n m : ℕ, ∃ R : Fin n → Fin m → Prop, (∃ x y, R x y) ∧
      Nonempty (G ≃g incidenceGraph R) := by
  classical
  let c : G.Coloring (Fin 2) := hG.some
  let A := {v : V // c v = 0}
  let B := {v : V // ¬ c v = 0}
  let x : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let y : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let R := fun i j => G.Adj (x i).val (y j).val
  let e := (x.sumCongr y).trans (Equiv.sumCompl (fun v : V => c v = 0))
  have hx i : e (.inl i) = (x i).val := rfl
  have hy j : e (.inr j) = (y j).val := rfl
  let g : incidenceGraph R ≃g G := ⟨e, by
    rintro (i|j) (i'|j')
    · change G.Adj (x i).val (x i').val ↔ False
      exact ⟨fun h => c.valid h ((x i).prop.trans (x i').prop.symm), False.elim⟩
    · exact Iff.rfl
    · exact G.adj_comm _ _
    · change G.Adj (y j).val (y j').val ↔ False
      have h1 : ∀ t, c (y t).val = 1 := fun t => by have h := (y t).prop; change c (y t).val ≠ 0 at h; omega
      exact ⟨fun h => c.valid h ((h1 j).trans (h1 j').symm), False.elim⟩⟩
  refine ⟨_,_,R,?_,⟨g.symm⟩⟩
  obtain ⟨u,v,h⟩ := hedge
  have h' := g.symm.map_rel_iff.mpr h
  generalize g.symm u = z at h'
  generalize g.symm v = w at h'
  rcases z with a|b <;> rcases w with a'|b'
  · exact False.elim h'
  · exact ⟨_,_,h'⟩
  · exact ⟨_,_,h'⟩
  · exact False.elim h'

namespace Step
variable {X Y : Type*} {R : X → Y → Prop} {k : ℕ}

private def parity (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private def hue (k : ℕ) : Vertex R k → Fin 2
  | .inl (.inl _) => 0
  | .inl (.inr _) => parity (k+1)
  | .inr (.inl true) => 1
  | .inr (.inl false) => parity (k+2)
  | .inr (.inr (_,i)) => parity (i.val+1)

private lemma hue_node (e : Edge R) (i : Fin (k+2)) :
    hue k (node e i) = parity i.val := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
  · simp only [node_zero]; rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨t,rfl⟩ | rfl
    · simp only [node_mid]; rfl
    · change hue k (node e (Fin.last (k+1))) = _
      rw [node_last]; rfl

private lemma hue_node_ne (e : Edge R) (i : Fin (k+1)) :
    hue k (node e i.castSucc) ≠ hue k (node e i.succ) := by
  rw [hue_node, hue_node]
  intro h
  have h' := congrArg Fin.val h
  simp only [parity, Fin.val_castSucc, Fin.val_succ] at h'
  omega

private lemma hue_spoke_ne (z : X⊕Y) :
    hue k (old (R:=R) z) ≠ hue k (apex (R:=R) z.isLeft) := by
  cases z with
  | inl x => exact zero_ne_one
  | inr y =>
    change parity (k+1) ≠ parity (k+2)
    intro h
    have := congrArg Fin.val h
    simp only [parity] at this
    omega

theorem bipartite (R : X → Y → Prop) (k : ℕ) : (graph R k).IsBipartite := by
  refine ⟨Coloring.mk (hue k) ?_⟩
  intro a b hab
  change _ ≠ _ ∧ _ at hab
  rcases hab.2 with (⟨e,i,rfl,rfl⟩|⟨z,rfl,rfl⟩) | (⟨e,i,rfl,rfl⟩|⟨z,rfl,rfl⟩)
  · exact hue_node_ne e i
  · exact hue_spoke_ne z
  · exact (hue_node_ne e i).symm
  · exact (hue_spoke_ne z).symm

private lemma reachable_node (e : Edge R) (i : Fin (k+2)) :
    (graph R k).Reachable (old (.inl e.val.1)) (node e i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => exact ih.trans (adj_node e i).reachable

/-- The added spokes connect each of the old sides to its apex; just one
subdivided edge then joins the two sides. -/
theorem connected_of_edge (R : X → Y → Prop) (k : ℕ) (h : ∃ x y, R x y) :
    (graph R k).Connected := by
  obtain ⟨x,y,hxy⟩ := h
  let e : Edge R := ⟨(x,y),hxy⟩
  have hl : ∀ x : X, (graph R k).Reachable (apex true) (old (.inl x)) :=
    fun x => (adj_apex_old (.inl x)).reachable
  have hr : ∀ y : Y, (graph R k).Reachable (apex false) (old (.inr y)) :=
    fun y => (adj_apex_old (.inr y)).reachable
  have hlr : (graph R k).Reachable (old (.inl x)) (old (.inr y)) :=
    by simpa [e] using reachable_node e (Fin.last (k+1))
  have hpair := ((hl x).trans hlr).trans (hr y).symm
  refine ((graph R k).connected_iff_exists_forall_reachable).2 ⟨apex true,?_⟩
  rintro ((x|y)|(a|⟨e,i⟩))
  · exact hl x
  · exact hpair.trans (hr y)
  · cases a
    · exact hpair
    · exact .rfl
  · simpa only [node_mid, middle] using (hl e.val.1).trans (reachable_node e i.castSucc.succ)

theorem exists_adj_of_edge (R : X → Y → Prop) (k : ℕ) (h : ∃ x y, R x y) :
    ∃ u v, (graph R k).Adj u v := by
  obtain ⟨x,_,_⟩ := h
  exact ⟨_,_,adj_apex_old (.inl x)⟩

end Step
end Erdos571
