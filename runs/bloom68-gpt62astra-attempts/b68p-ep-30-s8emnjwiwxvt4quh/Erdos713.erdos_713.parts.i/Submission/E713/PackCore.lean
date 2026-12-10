import Submission.E713.Gadget
import Submission.E713.FanLocal
/-! # Interfaces for counting pin certificates on a degree window -/
namespace E713.Pack
open SimpleGraph Finset Gadget
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The natural linear size `R` is comparable with the square root of the vertex count. -/
structure Window (R K : ℕ) : Prop where
  card_le : Fintype.card V ≤ R^2
  max_deg : ∀ x, G.degree x ≤ K*R
  min_active : ∀ x, 0 < G.degree x → R ≤ K*G.degree x

/-- A certification within a bounded cluster marked by `a`. Clusters at distinct marks are disjoint. -/
structure Clusters where
  marks : Finset V
  rooms : V → Finset V
  mark_mem : ∀ a ∈ marks, a ∈ rooms a
  separated : ∀ a ∈ marks, ∀ b ∈ marks, a ≠ b → Disjoint (rooms a) (rooms b)
  rel : V → Finset (V × V)
  symm : ∀ a, ∀ p ∈ rel a, p.swap ∈ rel a
  good : ∀ a ∈ marks, ∀ p ∈ rel a, p.1 ≠ p.2 ∧ G.Adj a p.1 ∧ G.Adj a p.2 ∧ 2 ≤ Fan.w G p.1 p.2
  buildPin : ∀ a ∈ marks, ∀ p ∈ rel a, ∀ b ∈ Fan.common G p.1 p.2, b ≠ a →
    ∃ P : PinAt G p.1 p.2, ∀ q, P.inside q ∈ insert b (rooms a)

noncomputable def Clusters.allPairs (C : Clusters G) := C.marks.biUnion C.rel
noncomputable def Clusters.total (C : Clusters G) : ℕ := ∑ a ∈ C.marks, (C.rel a).card

/-- A single certificate for each left terminal pair. `parts` includes its two endpoints. -/
structure Bottom where
  rel : Finset (V × V)
  pin : ∀ p ∈ rel, PinAt G p.1 p.2

noncomputable def Bottom.parts (E : Bottom G) (p : V × V) : Finset V :=
  if hp : p ∈ E.rel then univ.map (E.pin p hp).whole else ∅

/-- Bounds both the total and the two conditional loads of the certificates, together with a size lower bound. -/
structure Bottom.Loaded (E : Bottom G) (R K : ℕ) : Prop where
  many : R^4 ≤ K * E.rel.card
  global : ∀ z, (E.rel.filter fun p => z ∈ E.parts G p).card ≤ K*R^2
  row : ∀ d z, z ≠ d → (E.rel.filter fun p => p.1 = d ∧ z ∈ E.parts G p).card ≤ K*R
  col : ∀ d z, z ≠ d → (E.rel.filter fun p => p.2 = d ∧ z ∈ E.parts G p).card ≤ K*R

/-- A shield for a right pair includes both endpoints. Disjointness from it permits avoiding any small fixed set. -/
structure TopSupply where
  rel : Finset (V × V)
  shield : V × V → Finset V
  ends : ∀ p ∈ rel, p.1 ∈ shield p ∧ p.2 ∈ shield p ∧ p.1 ≠ p.2
  buildPlus : ∀ p ∈ rel, ∀ Z : Finset V, Z.card ≤ 10000 → Disjoint Z (shield p) →
    ∃ P : PlusAt G p.1 p.2, Disjoint (univ.map P.inside) Z

noncomputable def children (E : Bottom G) (q : V × V) :=
  E.rel.filter fun p => G.Adj q.1 p.1 ∧ G.Adj q.2 p.2

structure TopSupply.Loaded (E : Bottom G) (T : TopSupply G) (R K : ℕ) : Prop where
  joined : R^6 ≤ K * ∑ q ∈ T.rel, (children G E q).card
  row : ∀ d z, z ≠ d → (T.rel.filter fun p => p.1 = d ∧ z ∈ T.shield p).card ≤ K*R
  col : ∀ d z, z ≠ d → (T.rel.filter fun p => p.2 = d ∧ z ∈ T.shield p).card ≤ K*R

/-- Supplied pivot pair. `Z` can contain either pivot; private parts and the two new ports must avoid it. -/
def Linked (u y : V) : Prop := u ≠ y ∧ ∀ Z : Finset V, Z.card ≤ 5000 →
  ∃ x v, ∃ P : PinAt G u x, ∃ Q : PlusAt G y v,
    G.Adj x v ∧
    Disjoint (insert x (univ.map P.inside)) (insert y (insert u Z)) ∧
    Disjoint (insert v (univ.map Q.inside)) (insert y (insert u Z)) ∧
    Disjoint (insert x (univ.map P.inside)) (insert v (univ.map Q.inside))

noncomputable def links : Finset (V × V) := univ.filter fun p => Linked G p.1 p.2

end E713.Pack
