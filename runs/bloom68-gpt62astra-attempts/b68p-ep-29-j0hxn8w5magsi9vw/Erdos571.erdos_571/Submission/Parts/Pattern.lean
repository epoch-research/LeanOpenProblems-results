import Mathlib

namespace ET

/-- A finite bipartite template with two types of vertices (root and internal).
Edges have names; endpoint 0 is in the false color, endpoint 1 in the true color. -/
structure Pat where
  R : Type
  A : Type
  E : Type
  [fr : Fintype R]
  [fa : Fintype A]
  [fe : Fintype E]
  ep : E → Bool → R ⊕ A
  col : R ⊕ A → Bool
  ec : ∀ e i, col (ep e i) = i
  simple : Function.Injective ep
  priv : ∀ e, ∃ i a, ep e i = .inr a

attribute [instance] Pat.fr Pat.fa Pat.fe

namespace Pat
variable (P : Pat)
abbrev PV (t : ℕ) := P.R ⊕ (P.A × Fin t)

def vid {t : ℕ} (i : Fin t) : P.R ⊕ P.A → P.PV t
  | .inl r => .inl r
  | .inr a => .inr (a,i)

def orig {t : ℕ} : P.PV t → P.R ⊕ P.A
  | .inl r => .inl r
  | .inr (a,_) => .inr a

@[simp] theorem orig_vid {t} (i : Fin t) (v) : P.orig (P.vid i v) = v := by cases v <;> rfl

def graph (t : ℕ) : SimpleGraph (P.PV t) := SimpleGraph.fromRel fun u v =>
  ∃ (i : Fin t) (e : P.E), u = P.vid i (P.ep e false) ∧ v = P.vid i (P.ep e true)

/-- A clean power in a specified bicolored host, with a uniform (optional) swap of the colors. -/
def Occurs {V : Type} (t : ℕ) (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∃ (f : P.PV t ↪ V) (b : Bool),
    (∀ v, c (f v) = (P.col (P.orig v) ^^ b)) ∧
    ∀ (i : Fin t) (e : P.E), G.Adj (f (P.vid i (P.ep e false))) (f (P.vid i (P.ep e true)))

/-- A uniform embedding bound on all finite bipartite hosts. -/
def Upper (x : ℝ) : Prop :=
  ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool),
      (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
      C * (Fintype.card V : ℝ) ^ (1+x) < (G.edgeFinset.card : ℝ) → P.Occurs t G c

end Pat
end ET

namespace ET

/-- Ordered path system: a subdivision, with the branch vertices in the neighborhoods
of two different apices. `k` counts the internal vertices of each path (length k+1). -/
structure Link {V : Type} (G : SimpleGraph V) (c : V → Bool) (k : ℕ) where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  edges : Finset (X × Y)
  apex : Bool → V
  left : X → V
  right : Y → V
  mid : edges → Fin k → V
  inj : Function.Injective (Sum.elim apex (Sum.elim left (Sum.elim right (fun p : edges × Fin k => mid p.1 p.2))) : Bool ⊕ X ⊕ Y ⊕ (edges × Fin k) → V)
  spokeL : ∀ x, G.Adj (apex false) (left x)
  spokeR : ∀ y, G.Adj (apex true) (right y)
  path : ∀ e : edges, (left e.1.1 :: (List.ofFn (mid e) ++ [right e.1.2])).IsChain G.Adj

attribute [instance] Link.fx Link.fy

/-- Rich-path vs light-path dichotomy, in purely integer bounds. In the rich case
both parts have at least `s` vertices and the link is complete. -/
def LinkLemma : Prop := ∀ k s K : ℕ, 0 < s → 0 < K → ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool),
  (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) → ∀ d : ℕ, C ≤ d → 0 < Fintype.card V →
  (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → ∃ L : Link G c k,
    (s ≤ Fintype.card L.X ∧ s ≤ Fintype.card L.Y ∧ L.edges = Finset.univ) ∨
    (Fintype.card L.X + Fintype.card L.Y ≤ 2*K*d ∧
     d^(k+3) ≤ C * Fintype.card V * L.edges.card)

end ET
