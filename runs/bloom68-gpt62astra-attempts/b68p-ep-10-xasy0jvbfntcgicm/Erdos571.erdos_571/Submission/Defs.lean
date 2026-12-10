import FormalConjecturesUtil

namespace Erdos571
open SimpleGraph

/-- An edge-indexed finite pattern with indicated orientation of the bipartition. -/
structure Pat where
  V : Type
  E : Type
  [vfin : Fintype V]
  [efin : Fintype E]
  l : E → V
  r : E → V
  side : V → Bool
  side_l : ∀ i, side (l i) = false
  side_r : ∀ i, side (r i) = true

attribute [instance] Pat.vfin Pat.efin

/-- A not necessarily induced, injective copy of an edge-indexed pattern. -/
def Pat.In (F : Pat) {X : Type} (G : SimpleGraph X) : Prop :=
  ∃ f : F.V → X, Function.Injective f ∧ ∀ i, G.Adj (f (F.l i)) (f (F.r i))

/-- Any two-colouring orients all edges the same way. -/
def Pat.Aligned (F : Pat) : Prop := ∀ c : F.V → Bool, (∀ e, c (F.l e) ≠ c (F.r e)) →
  ∃ s : Bool, ∀ v, c v = Bool.xor s (F.side v)

open scoped Classical in
def Pat.Upper (F : Pat) (x : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (X : Type) [Fintype X] (G : SimpleGraph X),
    C * (Fintype.card X : ℝ) ^ (1+x) < G.edgeFinset.card → F.In G

/-- The vertices of the full two-apex augmentation. Parameter `k` counts *interiors*,
so the replacing paths have length `k+1`. -/
abbrev HubV (F : Pat) (k : ℕ) := Bool ⊕ (F.V ⊕ (F.E × Fin k))

/-- Position on a path replacing edge `e`; endpoints are the old vertices. -/
def hubPos (F : Pat) (k : ℕ) (e : F.E) (j : ℕ) : HubV F k :=
  if hj : j = 0 then .inr (.inl (F.l e)) else
  if hk : j ≤ k then .inr (.inr (e, ⟨j-1, by omega⟩)) else .inr (.inl (F.r e))

/-- Direct description of the embedding required by the transfer theorem. -/
def HubIn (F : Pat) (k : ℕ) {X : Type} (G : SimpleGraph X) : Prop :=
  ∃ f : HubV F k → X, Function.Injective f ∧
    (∀ v, G.Adj (f (.inl (F.side v))) (f (.inr (.inl v)))) ∧
    (∀ e j, j ≤ k → G.Adj (f (hubPos F k e j)) (f (hubPos F k e (j+1))))

/-- Oriented walks labelled by their positions. -/
def WalkSeq {X : Type} (G : SimpleGraph X) (j : ℕ) :=
  {w : Fin (j+1) → X // ∀ i : Fin j, G.Adj (w i.castSucc) (w i.succ)}

noncomputable instance {X : Type} [Fintype X] (G : SimpleGraph X) (j : ℕ) :
    Fintype (WalkSeq G j) := by classical unfold WalkSeq; infer_instance

noncomputable def numWalk {X : Type} [Fintype X] (G : SimpleGraph X) (j : ℕ) (u v : X) : ℕ := by
  classical exact Fintype.card {w : WalkSeq G j // w.val 0 = u ∧ w.val (Fin.last j) = v}

noncomputable def moment {X : Type} [Fintype X] (G : SimpleGraph X) (j : ℕ) : ℕ :=
  ∑ u : X, ∑ v : X, (numWalk G j u v)^2

end Erdos571

namespace Erdos571
open SimpleGraph

abbrev CycIdx (k : ℕ) := Fin (2*(k+1))
instance (k : ℕ) : NeZero (2*(k+1)) := ⟨by omega⟩

def CycSeq {X : Type} (G : SimpleGraph X) (k : ℕ) :=
  {w : CycIdx k → X // ∀ i, G.Adj (w i) (w (i+1))}

noncomputable instance {X : Type} [Fintype X] (G : SimpleGraph X) (k : ℕ) :
    Fintype (CycSeq G k) := by classical unfold CycSeq; infer_instance

noncomputable def badCycles {X : Type} [Fintype X] (G : SimpleGraph X) (k : ℕ) : ℕ := by
  classical exact Fintype.card {w : CycSeq G k // ¬ Function.Injective w.val}

/-- For the low moment case, a simple, coloured, light path of length k+3. -/
def GoodSeq {X : Type} [Fintype X] (G : SimpleGraph X) (k M : ℕ) (color : X → Fin (k+4))
    (a b : X) := {w : WalkSeq G (k+3) //
    w.val 0 = a ∧ w.val (Fin.last (k+3)) = b ∧
    (∀ i, color (w.val i) = i) ∧
    ∀ (i j : Fin (k+4)), i < j → j.val-i.val ≤ k+1 →
      numWalk G (j.val-i.val) (w.val i) (w.val j) ≤ M}

noncomputable instance {X : Type} [Fintype X] (G : SimpleGraph X) (k M : ℕ)
    (color : X → Fin (k+4)) (a b : X) : Fintype (GoodSeq G k M color a b) := by
  classical unfold GoodSeq; infer_instance

/-- A group of `t` disjoint `a`-sets, each with at least `b` private edges when `r`
common anchor vertices are included. Edges are unordered; orient representatives at will. -/
def Groups {X : Type} (G : SimpleGraph X) (r a b t : ℕ) : Prop :=
  ∃ (v : Fin r ⊕ (Fin t × Fin a) → X), Function.Injective v ∧
  ∃ (l h : Fin t → Fin b → Fin r ⊕ Fin a),
    let w (i : Fin t) := Sum.elim (fun j => v (.inl j)) (fun j => v (.inr (i,j)))
    (∀ i e, G.Adj (w i (l i e)) (w i (h i e))) ∧
    Function.Injective (fun p : Fin t × Fin b => s(w p.1 (l p.1 p.2), w p.1 (h p.1 p.2)))

end Erdos571
