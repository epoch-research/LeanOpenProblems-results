import Submission.HubPatternRows

/-! # The branch-edge transform `B_{m+1}(P)`

This variant keeps both hubs. Its iteration hypothesis is that **both** old
sides contain a nonroot. The row description below, which does not need that
hypothesis, enumerates the entire graph; in particular there are no edges from
the hubs to old roots or subdivision vertices.
-/

namespace PowerAlgebra.Pattern
open HubLift

variable {r a b : ℕ} (P : Pattern r a b) (m : ℕ)

/-- Retain the old roots, add two hub roots, replace each old edge by a path of
length `m+1`, and attach each old interior directly to its old side's hub. -/
def hubLift : Pattern (r+2) (a+m*b) ((m+1)*b+a) where
  side v := color P m (labelEquiv.symm v)
  left e := encode (oriented P m (rowEquiv.symm e)).1
  right e := encode (oriented P m (rowEquiv.symm e)).2
  left_side e := by simpa only [labelEquiv_symm_encode] using (oriented_colors P m (rowEquiv.symm e)).1
  right_side e := by simpa only [labelEquiv_symm_encode] using (oriented_colors P m (rowEquiv.symm e)).2
  simple := by
    intro e f h
    apply (rowEquiv (a := a) (b := b) (m := m)).symm.injective
    apply oriented_injective P m
    exact Prod.ext (labelEquiv.injective (congrArg Prod.fst h)) (labelEquiv.injective (congrArg Prod.snd h))
  root_independent e := (oriented_inner P m (rowEquiv.symm e)).imp exists_encode_inr exists_encode_inr

@[simp] lemma hubLift_side_encode (v : Vertex r a b m) : (P.hubLift m).side (encode v) = color P m v := by
  simp only [hubLift, labelEquiv_symm_encode]

@[simp] lemma hubLift_left_row (q : Row a b m) : (P.hubLift m).left (rowEquiv q) = encode (oriented P m q).1 := by
  simp only [hubLift, Equiv.symm_apply_apply]

@[simp] lemma hubLift_right_row (q : Row a b m) : (P.hubLift m).right (rowEquiv q) = encode (oriented P m q).2 := by
  simp only [hubLift, Equiv.symm_apply_apply]

private lemma hubLift_exists_row_iff {X : Type*} (F : Label (r+2) (a+m*b) → X) (x y : X) :
    (∃ e, (x = F ((P.hubLift m).left e) ∧ y = F ((P.hubLift m).right e)) ∨
          (x = F ((P.hubLift m).right e) ∧ y = F ((P.hubLift m).left e))) ↔
    ∃ q, (x = F (encode (start P m q)) ∧ y = F (encode (finish P m q))) ∨
         (x = F (encode (finish P m q)) ∧ y = F (encode (start P m q))) := by
  rw [← (rowEquiv (a := a) (b := b) (m := m)).exists_congr_right]
  refine exists_congr (fun q => ?_)
  rw [hubLift_left_row, hubLift_right_row]
  rcases oriented_cases P m q with h | h <;> rw [h]
  exact or_comm

/-- Traversal-order description of *all* undirected edges, independent of the
local parity reversals required by the `Pattern` representation. -/
theorem hubLift_graph_adj {x y} : (P.hubLift m).graph.Adj x y ↔
    ∃ q, (x = encode (start P m q) ∧ y = encode (finish P m q)) ∨
         (x = encode (finish P m q) ∧ y = encode (start P m q)) :=
  (P.hubLift m).graph_adj.trans (hubLift_exists_row_iff P m id x y)

theorem hubLift_segment (e : Fin b) (j : Fin (m+1)) :
    (P.hubLift m).graph.Adj (encode (point P m e j.castSucc)) (encode (point P m e j.succ)) :=
  (P.hubLift_graph_adj m).mpr ⟨.inl (j,e), Or.inl ⟨rfl,rfl⟩⟩

theorem hubLift_spoke (n : Fin a) : (P.hubLift m).graph.Adj
    (encode (.hub (P.side (.inr n)))) (encode (.branch (.inr n))) :=
  (P.hubLift_graph_adj m).mpr ⟨.inr n, Or.inl ⟨rfl,rfl⟩⟩

/-- Exact neighborhood of a new root: only old moving vertices of its OLD side. -/
theorem hubLift_hub_adj_iff (c : Bool) (x : Label (r+2) (a+m*b)) :
    (P.hubLift m).graph.Adj (encode (.hub c)) x ↔
    ∃ n, c = P.side (.inr n) ∧ x = encode (.branch (.inr n)) := by
  have inj := (labelEquiv (r := r) (a := a) (b := b) (m := m)).injective
  constructor
  · intro h
    rcases (P.hubLift_graph_adj m).mp h with ⟨(⟨j,e⟩ | n), hq⟩
    · rcases hq with h | h
      · exact (point_ne_hub P m e c j.castSucc (inj h.1).symm).elim
      · exact (point_ne_hub P m e c j.succ (inj h.1).symm).elim
    · rcases hq with h | h
      · exact ⟨n, Vertex.hub.inj (inj h.1), h.2⟩
      · have he : (Vertex.hub c : Vertex r a b m) = Vertex.branch (.inr n) := inj h.1
        cases he
  · rintro ⟨n,rfl,rfl⟩; exact P.hubLift_spoke m n

/-- Traversal-order description inside a single petal of the clean power. -/
theorem hubLift_powerGraph_adj {t : ℕ} {x y} : ((P.hubLift m).powerGraph t).Adj x y ↔
    ∃ (i : Fin t) (q : Row a b m),
      (x = liftLabel i (encode (start P m q)) ∧ y = liftLabel i (encode (finish P m q))) ∨
      (x = liftLabel i (encode (finish P m q)) ∧ y = liftLabel i (encode (start P m q))) :=
  (P.hubLift m).powerGraph_adj.trans (exists_congr fun i => hubLift_exists_row_iff P m (liftLabel i) x y)

/-- Exact change in the edge and moving-vertex counts. -/
theorem hubLift_budget (a b m : ℕ) : ((m+1)*b+a) - (a+m*b) = b := by
  rw [Nat.succ_mul]; omega

end PowerAlgebra.Pattern
