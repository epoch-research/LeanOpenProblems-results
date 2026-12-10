import Submission.Layout

/-! Intermediate finitary packing assertions. -/
noncomputable section
open scoped Classical
open SimpleGraph ErdosGallaiPathPartition
namespace EG
universe u

/-- Close capped eligible intervals of a family of paths. -/
def CapClaim : Prop := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Finset (PathPiece G)) (D : Finset V) (K : ES V) (B L : ℕ), 0 < B →
    (P : Set (PathPiece G)).PairwiseDisjoint PathPiece.edgeSet →
    Disjoint (P.biUnion PathE) K →
    (∀ p ∈ P, ∀ x ∈ p.walk.support, ∀ y ∈ p.walk.support, x ∈ D → y ∈ D → x ≠ y →
      ∀ F ⊆ K, F.card ≤ P.card * L → load F x < B → load F y < B →
      ∃ q : G.Walk x y, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ L ∧ q.edges.toFinset ⊆ K \ F ∧
        (∀ z ∈ q.support, z ∈ p.walk.support ∨ z ∈ D → z = x ∨ z = y)) →
    ∃ (Q : Pack G) (F : ES V) (Y : Finset V), F ⊆ K ∧ F.card ≤ P.card * L ∧
      (∀ x ∈ D, load F x ≤ B) ∧ Y ⊆ D ∧ B * Y.card ≤ 2 * P.card ∧
      Q.parts.card ≤ 3 * P.card ∧ Q.used ⊆ P.biUnion PathE ∪ F ∧
      ∀ e ∈ P.biUnion PathE, Hits (D \ Y) e → e ∈ Q.used

/-- Exceptional low-degree edges: paired short subpaths. -/
def TwinClaim : Prop := ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {m : ℕ} (T : Classes G A m) (J : Layout T), 1024 ≤ m →
    m^1000000 ≤ Fintype.card V → Fintype.card V ≤ m^1000001 →
    ∀ F₀ : ES V, F₀ ⊆ Zone G J.S T.W → (∀ x ∈ T.D \ J.S, load F₀ x ≤ 256) →
    ∃ P : Pack G, P.parts.card ≤ 20 * Fintype.card V ∧
      OutE G T.D J.S ∩ J.H ⊆ P.used ∧
      P.used ⊆ (OutE G T.D J.S ∩ J.H) ∪ (Zone G J.S T.W \ F₀)

/-- Final payment of all remaining boundary edges at most of the surviving ports. -/
def PayClaim : Prop := CapClaim.{u} → ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {A : Finset V}
    {m : ℕ} (T : Classes G A m) (J : Layout T), 1024 ≤ m → m^1000000 ≤ Fintype.card V →
    ∀ (D' : Finset V), D' ⊆ T.D \ J.S → ∀ (P : Pack G),
    (∀ x ∈ D', ∀ y ∉ J.S, G.Adj x y → s(x,y) ∈ P.used) →
    (∀ x ∈ D', ∀ y ∈ T.wit (T.col x), s(x,y) ∉ P.used) →
    ∃ (Q : Pack G) (R : Finset V), R ⊆ D' ∧ 256 * (D' \ R).card ≤ 8 * Fintype.card V ∧
      Q.parts.card ≤ P.parts.card + 525 * Fintype.card V ∧ CoversAt Q R
end EG
