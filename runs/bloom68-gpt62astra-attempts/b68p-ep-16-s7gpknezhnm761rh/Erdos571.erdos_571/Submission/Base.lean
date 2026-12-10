import FormalConjecturesUtil

/-!
# Patterns for the rational Turán exponents construction

A rooted template with `a` private vertices and `b` edges is used at exponent
`2 - a/b`. Its `p`-th power is a *single* graph: the roots are shared but the
private vertices in different copies are disjoint.

* `Generate` starts with stars. Subdividing each edge into `k+1` edges and
  giving each old private vertex a spoke to a new root of the appropriate
  color changes `(a,b)` to `(a+k*b, a+(k+1)*b)`. Euclidean division generates
  all rational ratios in `(0,1]` this way.
* `Transform` proves the upper-bound step using paths in almost-regular
  hosts. Light paths give a dense auxiliary graph between two neighborhoods;
  if heavy paths predominate at a shorter length, their rich endpoint pairs
  allow the capped subdivision to be routed directly.
* `LowerHost` constructs dense finite-field hosts excluding a sufficiently
  large power. On any disjoint packing, interpolation at its distinct edges
  gives a polynomial relation in the host parameters and vertex coordinates.
  After a nonvanishing specialization, the polynomial grid bound limits the
  number of different images of a chosen private vertex in the packing.
* `Asym` translates the resulting bounds into `IsTheta` for `extremalNumber`.
-/

namespace E571

/-- An edge-indexed pattern, with a designated bipartition. -/
structure Pat where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  l : E → V
  r : E → V
  col : V → Bool

attribute [instance] Pat.fv Pat.fe

abbrev Pat.Bip (P : Pat) := ∀ e, P.col (P.l e) ≠ P.col (P.r e)

def Pat.Fits (P : Pat) {X : Type} (G : SimpleGraph X) (s : X → Bool) : Prop :=
  ∃ f : P.V ↪ X, (∀ e, G.Adj (f (P.l e)) (f (P.r e))) ∧
    ((∀ v, s (f v) = P.col v) ∨ (∀ v, s (f v) = !(P.col v)))

open scoped Classical in
def Pat.Upper (P : Pat) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (s : X → Bool),
    (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) →
    C * (Fintype.card X : ℝ) ^ α < G.edgeFinset.card → P.Fits G s

/-- Rooted template with roots `R` shared and private vertices `U` replicated. -/
structure RP where
  R : Type
  U : Type
  E : Type
  [fr : Fintype R]
  [fu : Fintype U]
  [fe : Fintype E]
  l : E → R ⊕ U
  r : E → R ⊕ U
  col : R ⊕ U → Bool

attribute [instance] RP.fr RP.fu RP.fe

def RP.place (P : RP) {p : ℕ} (i : Fin p) : P.R ⊕ P.U → P.R ⊕ (Fin p × P.U) :=
  Sum.map id (fun u => (i,u))

def RP.power (P : RP) (p : ℕ) : Pat where
  V := P.R ⊕ (Fin p × P.U)
  E := Fin p × P.E
  l := fun e => P.place e.1 (P.l e.2)
  r := fun e => P.place e.1 (P.r e.2)
  col := fun v => P.col (Sum.map id Prod.snd v)

abbrev RP.Bip (P : RP) := ∀ e, P.col (P.l e) ≠ P.col (P.r e)

def RP.Simple (P : RP) := Function.Injective (fun e => s(P.l e, P.r e))

def RP.RootIndependent (P : RP) := ∀ e, (∃ u, P.l e = Sum.inr u) ∨ (∃ u, P.r e = Sum.inr u)

/-- Underlying undirected simple graph (loops discarded). -/
def Pat.graph (P : Pat) : SimpleGraph P.V :=
  SimpleGraph.fromEdgeSet (Set.range (fun e => s(P.l e, P.r e)))

open scoped Classical in
noncomputable abbrev edgeCount {X : Type} [Fintype X] (G : SimpleGraph X) := G.edgeFinset.card

end E571
