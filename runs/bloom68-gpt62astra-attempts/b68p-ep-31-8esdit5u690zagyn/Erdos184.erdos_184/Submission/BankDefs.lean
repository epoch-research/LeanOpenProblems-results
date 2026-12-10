import Submission.Interfaces
import Submission.Sampling
import Submission.Layers

/-! Interfaces for routing within sampled banks in groups of linked clusters. -/
open SimpleGraph Finset
open scoped Classical
namespace EG184
variable {V : Type*} [Fintype V]

noncomputable def bankLink (G : SimpleGraph V) (C D : Finset V) (x y : V) : Prop := x ∈ C ∧ y ∈ D ∧ G.Adj x y

/-- Outer graph on the (strongly expanding) parts, with arcs representing
sufficiently large sets of edges. -/
noncomputable def coarse (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (n : ℕ) : SimpleGraph P.parts where
  Adj C D := C ≠ D ∧ (n : ℝ) ^ (1.25 : ℝ) ≤ (G.interedges C.val D.val).card
  symm := ⟨fun C D h => ⟨h.1.symm, h.2.trans_eq (by have := G.symm; exact_mod_cast Rel.card_interedges_comm C.val D.val)⟩⟩

noncomputable def partOf (P : Finpartition (univ : Finset V)) (x : V) : ↥P.parts :=
  ⟨P.part x, P.part_mem.mpr (mem_univ _)⟩
noncomputable def zone (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (n : ℕ) (x : V) :
    (coarse G P n).ConnectedComponent := (coarse G P n).connectedComponentMk (partOf P x)

def across {Z : Type*} (G : SimpleGraph V) (z : V → Z) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ z a ≠ z b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

structure SafeBank {Z : Type*} (G : SimpleGraph V) (z : V → Z) (n : ℕ) (T : Finset V) : Prop where
  size_le : (T.card : ℝ) ≤ 3 * (n : ℝ) ^ (0.99 : ℝ)
  deg : ∀ x, (n : ℝ) ^ (0.985 : ℝ) ≤ (degInto G T x : ℝ)
  reach : ∀ (F : SimpleGraph V) (D : Finset V),
    (D.card : ℝ) ≤ (n : ℝ) ^ (0.08 : ℝ) → (F.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ (1.03 : ℝ) →
    (∀ x, (F.degree x : ℝ) ≤ (n : ℝ) ^ (0.96 : ℝ)) →
    ∀ a b : ↥(T \ D), z a = z b → (Routing.residual G F T D).Reachable a b

/-- Tests and link capacities measured in the unused graph H; the coarse
connectivity and threshold were defined in the original graph G. -/
structure ClusterHits (G H : SimpleGraph V) (P : Finpartition (univ : Finset V)) (n : ℕ) (T : Finset V) : Prop where
  size_le : (T.card : ℝ) ≤ 3 * (n : ℝ) ^ (0.99 : ℝ)
  hit : ∀ C ∈ P.parts, Layers.Retains (Layers.family H C) T ((n : ℝ) ^ (0.985 : ℝ))
  links : ∀ C D : ↥P.parts, (coarse G P n).Adj C D →
    (n : ℝ) ^ (1.1 : ℝ) ≤ Sampling.linkEdges (bankLink H C.val D.val) T T

/-- A bank can connect a bounded collection of pairs in their respective zones.
The relation may include trivial pairs; repeated pairs are distinguished by the index. -/
def RoutesBank {Z : Type*} (G : SimpleGraph V) (z : V → Z) (n : ℕ) (T : Finset V) : Prop :=
  ∀ (k : ℕ) (_ : k ≤ n) (x y : Fin k → V),
    (∀ i, x i ∈ T ∧ y i ∈ T ∧ z (x i) = z (y i)) →
    (∀ v, ((univ.filter fun i => x i = v ∨ y i = v).card : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ)) →
    ∃ q : (i : Fin k) → G.Walk (x i) (y i), (∀ i, (q i).IsPath ∧ ∀ v ∈ (q i).support, v ∈ T) ∧
      Pairwise fun i j => Disjoint (q i).edgeSet (q j).edgeSet

abbrev SpokeIx (B : Bool → Finset V) := (i : Bool) × ({x : V // x ∉ B i} × Fin 2)
namespace SpokeIx
variable {B : Bool → Finset V}
def side (j : SpokeIx B) : Bool := j.1
def src (j : SpokeIx B) : V := j.2.1.val
end SpokeIx
structure Spokes (G : SimpleGraph V) (n : ℕ) (B : Bool → Finset V) where
  port : SpokeIx B → V
  adj : ∀ j, G.Adj j.src (port j)
  mem : ∀ j, port j ∈ B j.side
  inj : Function.Injective fun j => s(j.src, port j)
  load : ∀ v, ((univ.filter fun j => port j = v).card : ℝ) ≤ (n : ℝ) ^ (0.25 : ℝ)

end EG184
