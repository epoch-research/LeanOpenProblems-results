import Submission.Template
import Submission.Router

noncomputable section
open scoped Classical
namespace Erdos571

/-- A non-induced copy whose prescribed colors are respected, up to a global
color permutation, whenever the host has a proper coloring by two colors. -/
structure GoodCopy (P : Template) (t : ℕ) {V : Type} (G : SimpleGraph V) where
  f : P.V t ↪ V
  mapEdge : ∀ i e, G.Adj (f (P.lift i (P.src e))) (f (P.lift i (P.dst e)))
  recolor : ∀ c : V → Bool, (∀ x y, G.Adj x y → c x ≠ c y) →
    ∃ g : Bool → Bool, Function.Injective g ∧ ∀ v, c (f v) = g (P.col (P.forget v))

/-- All large-edge-count hosts contain a color-compatible copy. We put the
host order inside the universal quantifier so this also applies to small dense routers. -/
def AtScale (P : Template) (t : ℕ) (β C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C * (Fintype.card V : ℝ)^(1+β) < G.edgeFinset.card → Nonempty (GoodCopy P t G)

def Upper (P : Template) (β : ℝ) : Prop := ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ AtScale P t β C

/-- An anchored subdivision of a clean power. All paths have disjoint private
interiors. The two poles are indexed by the original colors. -/
structure Wiring (P : Template) (t k : ℕ) {V : Type} (G : SimpleGraph V) where
  pole : Bool ↪ V
  old : P.V t ↪ V
  mid : ((Fin t × P.E) × Fin k) ↪ V
  pole_old : ∀ b v, pole b ≠ old v
  pole_mid : ∀ b q, pole b ≠ mid q
  old_mid : ∀ v q, old v ≠ mid q
  attach : ∀ v, G.Adj (pole (P.col (P.forget v))) (old v)
  chain : ∀ i e, (old (P.lift i (P.src e)) :: (List.ofFn (fun j => mid ((i,e),j)) ++ [old (P.lift i (P.dst e))])).IsChain G.Adj

end Erdos571
