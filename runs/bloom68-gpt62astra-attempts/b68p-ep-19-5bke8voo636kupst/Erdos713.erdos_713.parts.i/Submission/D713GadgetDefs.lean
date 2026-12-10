import Submission.D713Interfaces

/-! The positive split test. `Edge` lists *all* the required incidences;
`mkCopy` is the placement API (there are no nonedge conditions). -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713.Gadget
open SimpleGraph Function

abbrev k (L : ℕ) := 4*L+1
abbrev Lines (x : Fin 7) := {y : Fin 8 // x ∈ side y}
abbrev Flag := (x : Fin 7) × Lines x
abbrev Link (L : ℕ) := Flag × Fin L
/-- `none` is the point itself, `some (y,i)` the state after link `i` on arm `y`. -/
abbrev Slot (L : ℕ) (x : Fin 7) := Option (Lines x × Fin L)
/-- One book at each line, one at the first witness of each link. -/
abbrev BookID (L : ℕ) := Fin 8 ⊕ Link L
/-- No geometric distinction is required between the two halves of the pages.
They allow a reverse lift to pay exactly half the pages at each end. -/
abbrev Page (L : ℕ) := Fin (4*L) ⊕ Fin (4*L)

theorem card_page (L : ℕ) : Fintype.card (Page L) = 2*k L-2 := by
  simp [Page,k]; omega

theorem lines_bounds (x : Fin 7) : 3 ≤ Fintype.card (Lines x) ∧ Fintype.card (Lines x) ≤ 4 := by
  fin_cases x <;> decide

theorem card_slot (L : ℕ) (x : Fin 7) :
    Fintype.card (Slot L x) = Fintype.card (Lines x)*L+1 := by simp [Slot]

theorem slot_le (L : ℕ) (x : Fin 7) : Fintype.card (Slot L x) ≤ k L := by
  rw [card_slot]; exact Nat.add_le_add_right (Nat.mul_le_mul_right L (lines_bounds x).2) 1

theorem slot_lower (L : ℕ) (x : Fin 7) : 3*L+1 ≤ Fintype.card (Slot L x) := by
  rw [card_slot]; exact Nat.add_le_add_right (Nat.mul_le_mul_right L (lines_bounds x).1) 1

/-- Disjoint roles; `near` is adjacent to the root, `far` to the mate. -/
inductive Vertex (L : ℕ) where
  | state (s : (x : Fin 7) × Slot L x)
  | root (r : BookID L)
  | other (j : Link L)
  | mate (r : BookID L)
  | near (r : BookID L) (p : Page L)
  | far (r : BookID L) (p : Page L)
  deriving DecidableEq, Fintype

variable {L : ℕ}

abbrev state (x : Fin 7) (s : Slot L x) : Vertex L := .state ⟨x,s⟩
abbrev point (x : Fin 7) : Vertex L := state x none
abbrev line (y : Fin 8) : Vertex L := .root (.inl y)
abbrev c (j : Link L) : Vertex L := .root (.inr j)
abbrev d (j : Link L) : Vertex L := .other j

def atStep (f : Flag) (i : Fin (L+1)) : Vertex L :=
  state f.1 (Fin.cases none (fun j ↦ some (f.2,j)) i)

@[simp] theorem atStep_zero (f : Flag) : atStep (L := L) f 0 = point f.1 := rfl
@[simp] theorem atStep_succ (f : Flag) (i : Fin L) : atStep f i.succ = state f.1 (some (f.2,i)) := rfl

abbrev before (j : Link L) : Vertex L := atStep j.1 j.2.castSucc
abbrev afterLink (j : Link L) : Vertex L := atStep j.1 j.2.succ
abbrev terminal (f : Flag) : Vertex L := atStep f (Fin.last L)

/-- Directed edge generators. Symmetrization is the only closure operation. -/
inductive Edge : Vertex L → Vertex L → Prop where
  | beforeC (j : Link L) : Edge (before j) (c j)
  | beforeD (j : Link L) : Edge (before j) (d j)
  | afterC (j : Link L) : Edge (afterLink j) (c j)
  | afterD (j : Link L) : Edge (afterLink j) (d j)
  | thin (f : Flag) : Edge (terminal f) (line f.2.1)
  | spine (r : BookID L) : Edge (.root r) (.mate r)
  | first (r : BookID L) (p : Page L) : Edge (.root r) (.near r p)
  | middle (r : BookID L) (p : Page L) : Edge (.near r p) (.far r p)
  | last (r : BookID L) (p : Page L) : Edge (.far r p) (.mate r)

def H (L : ℕ) : SimpleGraph (Vertex L) := fromRel Edge

def color : Vertex L → Fin 2
  | .state _ | .mate _ | .near .. => 0
  | .root _ | .other _ | .far .. => 1

theorem Edge.color_ne {v w : Vertex L} (e : Edge v w) : color v ≠ color w := by
  cases e <;> exact of_decide_eq_true rfl

theorem Edge.adj {v w : Vertex L} (e : Edge v w) : (H L).Adj v w :=
  ⟨fun h ↦ e.color_ne (congrArg color h), Or.inl e⟩

theorem adj_iff {v w : Vertex L} : (H L).Adj v w ↔ Edge v w ∨ Edge w v :=
  ⟨fun h ↦ h.2, fun h ↦ h.elim Edge.adj (fun e ↦ e.adj.symm)⟩

def mkCopy {W : Type*} {G : SimpleGraph W} (f : Vertex L → W) (hf : Injective f)
    (edges : ∀ {v w}, Edge v w → G.Adj (f v) (f w)) : (H L).Copy G :=
  ⟨⟨f, fun h ↦ (adj_iff.mp h).elim edges (fun e ↦ (edges e).symm)⟩, hf⟩

theorem bipartite (L : ℕ) : (H L).IsBipartite :=
  ⟨Coloring.mk color fun h ↦ (adj_iff.mp h).elim Edge.color_ne (fun e ↦ e.color_ne.symm)⟩

open scoped Classical in
theorem two_edges (L : ℕ) : 2 ≤ (H L).edgeFinset.card := by
  apply Finset.one_lt_card_iff.mpr
  let a : BookID L := .inl 0
  let b : BookID L := .inl 1
  refine ⟨s(Vertex.root a, Vertex.mate a), s(Vertex.root b, Vertex.mate b), ?_, ?_, ?_⟩
  · exact (H L).mem_edgeFinset.mpr (Edge.spine a).adj
  · exact (H L).mem_edgeFinset.mpr (Edge.spine b).adj
  · simp [a, b]

end D713.Gadget
