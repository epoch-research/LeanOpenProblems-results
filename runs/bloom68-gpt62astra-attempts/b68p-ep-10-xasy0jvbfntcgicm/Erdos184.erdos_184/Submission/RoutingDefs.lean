import Submission.Sampling
import Submission.Paths

/-! Interfaces for buying batches of edges with robust return paths. -/
open SimpleGraph Finset Function
open scoped Classical
namespace EGSolve.Pool
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- A path uses only return vertices apart from its two ends. Every edge actually uses a return. -/
structure Links (G F : SimpleGraph V) (R : Finset V) {m : ℕ} (x y : Fin m → V) where
  p : ∀ i, G.Walk (x i) (y i)
  simple : ∀ i, (p i).IsPath
  inside : ∀ i z, z ∈ (p i).support → z = x i ∨ z = y i ∨ z ∈ R
  separate : Pairwise fun i j => List.Disjoint (p i).support (p j).support
  fresh : Disjoint (⨆ i, (p i).toSubgraph.spanningCoe) F
  touches : ∀ ⦃v w⦄, (⨆ i, (p i).toSubgraph.spanningCoe).Adj v w → v ∈ R ∨ w ∈ R
  degree : (⨆ i, (p i).toSubgraph.spanningCoe).maxDegree ≤ 2

/-- Ability to route one batch in the presence of previous edge faults. -/
def CanRoute (G : SimpleGraph V) (R : Finset V) (P : Finset (Finset V)) (D cap : ℕ) : Prop :=
  ∀ (F : SimpleGraph V), F.maxDegree ≤ D/100 → ∀ (m : ℕ), m ≤ cap → ∀ (x y : Fin m → V),
    (∀ i, x i ∉ R ∧ y i ∉ R ∧ x i ≠ y i ∧ ∃ B ∈ P, x i ∈ B ∧ y i ∈ B) →
    (Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j}) → Nonempty (Links G F R x y)

/-- Add `L` to the fault graph, not `A`: only the return edges need fault accounting. -/
def Buy (G : SimpleGraph V) (R : Finset V) (D : ℕ) (A : SimpleGraph V) (price : ℕ) : Prop :=
  ∀ (F : SimpleGraph V), F.maxDegree ≤ D/100 → ∃ L : SimpleGraph V,
    L ≤ G ∧ Disjoint L F ∧ L.maxDegree ≤ 2 ∧ (∀ ⦃v w⦄, L.Adj v w → v ∈ R ∨ w ∈ R) ∧
    Budget (A ⊔ L) price

/-- Buy one class of internally assigned paths, closing each path separately. -/
def CanBuyPaths (G : SimpleGraph V) (R : Finset V) (P : Finset (Finset V)) (D cap : ℕ) : Prop :=
  ∀ (m : ℕ), m ≤ cap → ∀ (x y : Fin m → V) (p : ∀ i, G.Walk (x i) (y i)),
    (∀ i, (p i).IsPath ∧ x i ≠ y i ∧ ∃ B ∈ P, ∀ v ∈ (p i).support, v ∈ B ∧ v ∉ R) →
    (Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j}) →
    (Pairwise fun i j => Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet) →
    Buy G R D (⨆ i, (p i).toSubgraph.spanningCoe) m

/-- Buy all members of a matching between two fixed blocks at bounded price. -/
def CanBuyMatching (G : SimpleGraph V) (R : Finset V) (P : Finset (Finset V)) (D cap : ℕ) : Prop :=
  ∀ (m : ℕ), m ≤ cap → ∀ (x y : Fin m → V), (∀ i, G.Adj (x i) (y i)) →
    (∃ B ∈ P, ∃ C ∈ P, ∀ i, x i ∈ B ∧ y i ∈ C ∧ x i ∉ R ∧ y i ∉ R) →
    (Pairwise fun i j => Disjoint ({x i, y i} : Finset V) {x j, y j}) →
    Buy G R D (⨆ i, SimpleGraph.edge (x i) (y i)) 2

/-- All of the specified edges `A` are partitioned into individually buyable batches. -/
structure Schedule (G : SimpleGraph V) (R : Finset V) (D : ℕ) (A : SimpleGraph V) where
  m : ℕ
  item : Fin m → SimpleGraph V
  price : Fin m → ℕ
  disj : Pairwise fun i j => Disjoint (item i) (item j)
  total : (⨆ i, item i) = A
  buy : ∀ i, Buy G R D (item i) (price i)

def inside (G : SimpleGraph V) (T : Finset V) (P : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ T ∧ y ∈ T ∧ ∃ B ∈ P, x ∈ B ∧ y ∈ B
  symm := ⟨fun _ _ ⟨h,hx,hy,B,hB,hxB,hyB⟩ => ⟨h.symm,hy,hx,B,hB,hyB,hxB⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def across (G : SimpleGraph V) (T : Finset V) (P : Finset (Finset V)) : SimpleGraph V where
  Adj x y := (Hierarchy.crossGraph G P).Adj x y ∧ x ∈ T ∧ y ∈ T
  symm := ⟨fun _ _ ⟨h,hx,hy⟩ => ⟨h.symm,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

end
end EGSolve.Pool
