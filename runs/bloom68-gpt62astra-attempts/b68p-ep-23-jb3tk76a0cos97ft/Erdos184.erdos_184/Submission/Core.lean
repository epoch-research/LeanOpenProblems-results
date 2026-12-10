import FormalConjecturesUtil

/-!
# Cycle and edge packings

The accounting uses ambient unordered edges. `Pack` is a partial edge partition into
simple cycles and singleton edges. `FR` (fractional retirement) asks for a linear-cost
packing that isolates at least half the vertices of a sufficiently large high-degree set.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace EG
universe u
abbrev ES (V : Type u) := Finset (Sym2 V)
variable {V : Type u}

def GEdges [Fintype V] (G : SimpleGraph V) : ES V := G.edgeFinset

def Good (G : SimpleGraph V) (s : ES V) : Prop :=
  (∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.edges.toFinset = s) ∨
  ∃ e ∈ G.edgeSet, {e} = s

structure Pack (G : SimpleGraph V) where
  parts : Finset (ES V)
  good : ∀ s ∈ parts, Good G s
  sep : (parts : Set (ES V)).PairwiseDisjoint id

def Pack.used {G : SimpleGraph V} (P : Pack G) : ES V := P.parts.biUnion id

def CoversAt {G : SimpleGraph V} (P : Pack G) (R : Finset V) : Prop :=
  ∀ a ∈ R, ∀ b, G.Adj a b → s(a,b) ∈ P.used

def FR (N C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (A : Finset V),
    N ≤ Fintype.card V → Fintype.card V ≤ 7 * A.card →
    (∀ a ∈ A, ((Fintype.card V : ℝ) ^ ((99999 : ℝ) / 100000)) ≤ G.degree a) →
    ∃ (P : Pack G) (R : Finset V), R ⊆ A ∧ A.card ≤ 2 * R.card ∧
      P.parts.card ≤ C * Fintype.card V ∧ CoversAt P R

end EG
