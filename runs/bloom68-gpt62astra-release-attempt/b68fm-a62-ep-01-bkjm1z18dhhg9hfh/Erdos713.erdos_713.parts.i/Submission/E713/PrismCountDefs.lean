import Submission.E713.PrismDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos713Partial.Prism
open SimpleGraph

/-- All multiplicities below count *indexed* entries. Four rows occupy colors 0,1,2,3;
all witnesses occupy color 4. Two palettes may be different. -/
structure Entries {V : Type} (G : SimpleGraph V) (I : Type) where
  x : I → V
  y : I → V
  z : I → V
  w : I → V
  pal : I → Bool → Bool → V
  color : V → Fin 5
  cx : ∀ i, color (x i) = 0
  cy : ∀ i, color (y i) = 1
  cz : ∀ i, color (z i) = 2
  cw : ∀ i, color (w i) = 3
  cp : ∀ i b e, color (pal i b e) = 4
  pal_ne : ∀ i b, pal i b false ≠ pal i b true
  ax : ∀ i b e, G.Adj (x i) (pal i b e)
  ay : ∀ i b e, G.Adj (y i) (pal i b e)
  az : ∀ i e, G.Adj (z i) (pal i false e)
  aw : ∀ i e, G.Adj (w i) (pal i true e)

noncomputable abbrev num {I : Type*} (p : I → Prop) := Nat.card {i // p i}

structure EntryCap {V I : Type} {G : SimpleGraph V} (s : Entries G I) (h A B C : ℕ) : Prop where
  hx : Nat.card (Set.range s.x) ≤ h
  hy : Nat.card (Set.range s.y) ≤ h
  hz : Nat.card (Set.range s.z) ≤ h
  xz : ∀ v u, num (fun i ↦ s.x i = v ∧ s.z i = u) ≤ A
  yz : ∀ v u, num (fun i ↦ s.y i = v ∧ s.z i = u) ≤ A
  xy : ∀ v u, num (fun i ↦ s.x i = v ∧ s.y i = u) ≤ B
  res : ∀ v u, num (fun i ↦ (∃ b e, s.pal i b e = v) ∧ (s.x i = u ∨ s.y i = u ∨ s.z i = u)) ≤ C

def PairedBound : Prop := ∃ K : ℝ, 0 < K ∧ ∀ {V I : Type} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (s : Entries G I) {h A B C : ℕ}, 0 < h → 0 < A → 0 < B → 0 < C →
    J.Free G → EntryCap s h A B C → (Nat.card I : ℝ) ≤ K *
      (h * ((A:ℝ)+C) + (h:ℝ)^(3/2+1/32 : ℝ) * Real.sqrt ((A:ℝ)*(A+B+C)))

/-- A directed presentation of a (possibly parallel-edge) symmetric multigraph. -/
structure SymArcs (X E : Type) where
  src : E → X
  dst : E → X
  rev : E ≃ E
  rev_rev : ∀ e, rev (rev e) = e
  src_rev : ∀ e, src (rev e) = dst e
  dst_rev : ∀ e, dst (rev e) = src e

def Cycles {X E : Type} (g : SymArcs X E) := {f : Ix → E // ∀ i, g.dst (f i) = g.src (f (i+1))}

/-- The forbidden comparisons have bounded local multiplicity after choosing the current
vertex and an old arc/vertex. Edge comparisons are invariant under reversal. -/
structure Conflicts {X E : Type} (g : SymArcs X E) (b : ℕ) where
  edge : E → E → Prop
  vert : X → X → Prop
  edge_symm : ∀ ⦃e f⦄, edge e f → edge f e
  vert_symm : ∀ ⦃x y⦄, vert x y → vert y x
  rev_iff : ∀ e f, edge (g.rev e) f ↔ edge e f
  ec : ∀ x f, num (fun e ↦ g.src e = x ∧ edge e f) ≤ b
  vc : ∀ x y, num (fun e ↦ g.src e = x ∧ vert (g.dst e) y) ≤ b

def Clean {X E : Type} {g : SymArcs X E} {b : ℕ} (c : Conflicts g b) (f : Cycles g) :=
  ∀ i j, i ≠ j → ¬c.edge (f.val i) (f.val j) ∧ ¬c.vert (g.src (f.val i)) (g.src (f.val j))

/-- Average degree bound in a near-regular finite indexed multigraph with no clean 64-cycle. -/
def WalkBound : Prop := ∃ K : ℝ, 0 < K ∧ ∀ {X E : Type} [Fintype X] [Fintype E]
  (g : SymArcs X E) {b D : ℕ} (c : Conflicts g b), 0 < b → 0 < Nat.card X →
  (∀ x, num (fun e ↦ g.src e = x) ≤ D) → (D:ℝ) * Nat.card X ≤ 4 * Nat.card E →
  (¬∃ f : Cycles g, Clean c f) → (Nat.card E : ℝ) ≤ K*b*(Nat.card X : ℝ)^(1+1/32 : ℝ)

end Erdos713Partial.Prism
