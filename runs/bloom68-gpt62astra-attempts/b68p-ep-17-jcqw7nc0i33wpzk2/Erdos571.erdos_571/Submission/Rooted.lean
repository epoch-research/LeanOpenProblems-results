import Submission.Frame

namespace E571

/-- Small template for the algebraic lower bound. All edges touch a nonroot; a
fixed side labelling isn't needed in making the lower-bound certificate. -/
structure Shape where
  R : Type
  U : Type
  E : Type
  [fr : Fintype R]
  [fu : Fintype U]
  [fe : Fintype E]
  src : E → R ⊕ U
  dst : E → R ⊕ U
  col : R ⊕ U → Bool
  src_col (e) : col (src e) = false
  dst_col (e) : col (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))
  privateEdge (e : E) : (∃ u, src e = Sum.inr u) ∨ (∃ u, dst e = Sum.inr u)

attribute [instance] Shape.fr Shape.fu Shape.fe
attribute [simp] Shape.src_col Shape.dst_col

namespace Shape
abbrev Vert (T : Shape) (t : ℕ) := T.R ⊕ (Fin t × T.U)

def liftV (T : Shape) {t : ℕ} (i : Fin t) : T.R ⊕ T.U → T.Vert t
  | .inl r => .inl r
  | .inr u => .inr (i,u)

def Copy (T : Shape) (t : ℕ) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : T.Vert t ↪ W, ∀ i e, G.Adj (f (T.liftV i (T.src e))) (f (T.liftV i (T.dst e)))
end Shape
end E571
