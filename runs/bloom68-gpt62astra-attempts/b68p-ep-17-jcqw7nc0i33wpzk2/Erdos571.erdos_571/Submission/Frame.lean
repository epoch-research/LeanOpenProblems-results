import Mathlib

namespace E571

/-- An oriented presentation of a finite bipartite pattern; every edge goes from false to true. -/
structure Frame where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  col : V → Bool
  src : E → V
  dst : E → V
  src_col (e) : col (src e) = false
  dst_col (e) : col (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))

attribute [instance] Frame.fv Frame.fe
attribute [simp] Frame.src_col Frame.dst_col

namespace Frame

def graph (F : Frame) : SimpleGraph F.V := SimpleGraph.fromRel (fun u v => ∃ e, F.src e = u ∧ F.dst e = v)

def Rigid (F : Frame) : Prop := ∀ c : F.V → Bool, (∀ e, c (F.src e) ≠ c (F.dst e)) →
  ∃ s : Bool, ∀ v, c v = xor (F.col v) s

/-- There exists a labelled copy of F. -/
def Occurs (F : Frame) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : F.V ↪ W, ∀ e, G.Adj (f (F.src e)) (f (F.dst e))

/-- `k` counts intermediate vertices, so that replacement paths have length `k+1`. -/
abbrev Nodes (F : Frame) (k : ℕ) := Bool ⊕ (F.V ⊕ F.E × Fin k)

abbrev pole {F : Frame} {k : ℕ} (s : Bool) : F.Nodes k := .inl s
abbrev old {F : Frame} {k : ℕ} (v : F.V) : F.Nodes k := .inr (.inl v)
abbrev mid {F : Frame} {k : ℕ} (e : F.E) (i : Fin k) : F.Nodes k := .inr (.inr (e,i))

def along (F : Frame) (k : ℕ) (e : F.E) (i : Fin (k+2)) : F.Nodes k :=
  if h : i.val = 0 then old (F.src e) else if h' : i.val ≤ k then mid e ⟨i.val-1, by omega⟩ else old (F.dst e)

/-- Host contains the two-anchor layout. -/
def Anchored (F : Frame) (k : ℕ) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : F.Nodes k ↪ W, (∀ v : F.V, G.Adj (f (pole (F.col v))) (f (old v))) ∧
    ∀ e (i : Fin (k+1)), G.Adj (f (F.along k e i.castSucc)) (f (F.along k e i.succ))

/-- Uniform global upper bound, expressed on arbitrary finite hosts. -/
def Upper (F : Frame) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
    ¬ F.Occurs G → (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1+b)

end Frame
end E571
