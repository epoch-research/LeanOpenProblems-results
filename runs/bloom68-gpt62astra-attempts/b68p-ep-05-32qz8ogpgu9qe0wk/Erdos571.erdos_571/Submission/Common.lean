import FormalConjecturesUtil

/-!
# Rooted templates and capped subdivisions

A template has `a` private vertices and `b` edges. Its `t`-th power glues `t`
copies at the roots, leaving all private vertices distinct. We construct templates
for which every fixed power has extremal number `O(n^(1+u))`, where `u = 1-a/b`.

The construction in `Extension` subdivides each edge to length `k` and attaches
one new root to the old private vertices of each color. The upper bound uses a
smaller bipartite graph in the host: its two sides are adjacent to two distinct
caps, and all its edges lift to paths with private interiors (`Caps`). In the
sparse-fiber case, many paths of length `k+2` furnish a dense such graph after
fixing their ends (`Light`). When short paths have rich fibers, their last edges
furnish a subgraph of large minimum degree (`Reservoir`). This supplies the
additional path lengths needed for a complete bipartite capped shadow (`RichEmbed`).
The resulting transfer on exponents is `u ↦ 1/(k+1-u)`.

Starting at a rooted edge, these operations reach every rational increment in
`[0,1)` (`Exponents`). For the reverse extremal inequality, a polynomial grid
certificate excludes a sufficiently large clean power on every level of a system
of finite-field polynomials; the largest level has enough edges (`Lower`).
-/

namespace Ex571
open SimpleGraph Finset
noncomputable section
open scoped Classical

/-- A finite rooted graph, presented by its oriented bipartite edge list. -/
structure Tpl where
  R : Type
  I : Type
  E : Type
  [fr : Fintype R]
  [fi : Fintype I]
  [fe : Fintype E]
  lo : E → R ⊕ I
  hi : E → R ⊕ I
  col : R ⊕ I → Bool
  clo : ∀ e, col (lo e) = false
  chi : ∀ e, col (hi e) = true
  uniq : Function.Injective (fun e => (lo e, hi e))
  touched : ∀ e, (lo e).isRight = true ∨ (hi e).isRight = true
attribute [instance] Tpl.fr Tpl.fi Tpl.fe

namespace Tpl
abbrev a (T : Tpl) := Fintype.card T.I
abbrev b (T : Tpl) := Fintype.card T.E
abbrev PV (T : Tpl) (t : ℕ) := T.R ⊕ (Fin t × T.I)
def inc (T : Tpl) {t : ℕ} (i : Fin t) : T.R ⊕ T.I → T.PV t := Sum.map id (i, ·)
def pc (T : Tpl) {t : ℕ} : T.PV t → Bool := Sum.elim (fun r => T.col (.inl r)) (fun p => T.col (.inr p.2))
def power (T : Tpl) (t : ℕ) : SimpleGraph (T.PV t) :=
  SimpleGraph.fromRel (fun x y => ∃ (i : Fin t) (e : T.E), x = T.inc i (T.lo e) ∧ y = T.inc i (T.hi e))

/-- An oriented model, with one global side swap allowed. -/
def Seen (T : Tpl) (t : ℕ) {V : Type} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∃ (f : T.PV t ↪ V) (s : Bool), (∀ v, c (f v) = xor (T.pc v) s) ∧
    ∀ i e, G.Adj (f (T.inc i (T.lo e))) (f (T.inc i (T.hi e)))
end Tpl

def Proper {V : Type} (G : SimpleGraph V) (c : V → Bool) : Prop := ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

def Forces (T : Tpl) (t : ℕ) (s : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool), Proper G c →
    C * (Fintype.card V : ℝ) ^ (1+s) < G.edgeFinset.card → T.Seen t G c

/-- A small dense shadow in the host, with private length-k paths for all shadow edges.
Paths are lists including both endpoints. -/
structure Caps {V : Type} (G : SimpleGraph V) (k : ℕ) where
  s : V
  t : V
  st : s ≠ t
  L : Finset V
  R : Finset V
  disj : Disjoint L R
  outside : s ∉ L ∪ R ∧ t ∉ L ∪ R
  leftAdj : ∀ x ∈ L, G.Adj s x
  rightAdj : ∀ y ∈ R, G.Adj t y
  E : Finset (V × V)
  ends : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ R
  mid : V × V → List V
  len : ∀ e ∈ E, (mid e).length = k-1
  chain : ∀ e ∈ E, (e.1 :: mid e ++ [e.2]).IsChain G.Adj
  nodup : ∀ e ∈ E, (mid e).Nodup
  privateV : ∀ e ∈ E, ∀ x ∈ mid e, x ≠ s ∧ x ≠ t ∧ x ∉ L ∪ R
  privateE : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (mid e).Disjoint (mid f)

/-- It suffices to construct a shadow of arbitrarily large normalized density. -/
def Transfer (k : ℕ) (u v : ℝ) : Prop := ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool), Proper G c →
    D * (Fintype.card V : ℝ) ^ (1+v) < G.edgeFinset.card →
    ∃ H : Caps G k, C * ((H.L.card + H.R.card : ℕ) : ℝ) ^ (1+u) < H.E.card

end
end Ex571
