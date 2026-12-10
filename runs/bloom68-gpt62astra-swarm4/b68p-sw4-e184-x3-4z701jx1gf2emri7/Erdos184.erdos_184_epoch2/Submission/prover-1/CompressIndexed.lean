import Submission.CompressPair
import Submission.CompressScheduledDefs

/-! Interface between routed local packing and the list-indexed global ledger. -/
namespace Erdos184.Local
open Finset
open scoped Classical
universe u

/-- A uniform estimate expressed with explicit packing witnesses. -/
def DenseLocal (V : Type u) (C T₀ : ℕ) : Prop :=
  ∀ T, T₀ ≤ T → ∀ (S : Finset V) (E : Edges V), Loopless E → Supported E S →
    S.card ≤ 2*T^10020 → Expands E S (T^9595) → ∃ q : Packing E, q.size ≤ C*S.card

/-- The large-peak packing-cost inequality after selecting the representative pairs. -/
def LiftEstimate (V : Type u) [Fintype V] (C T₀ : ℕ) : Prop :=
  ∀ T, T₀ ≤ T → ∀ (k : ℕ) (b : Fin k → Bank V) (U : Finset V) (R : Edges V),
    (∀ i, Supported (b i).edges (b i).verts) →
    (∀ i, Loopless (b i).edges) → Loopless R → Supported R U →
    (∀ i, Expands (b i).edges (b i).verts (T^9990)) → (∀ i, (b i).verts.card ≤ T^10020) →
    Pairwise (fun i j ↦ Disjoint (b i).edges (b j).edges) → (∀ i, Disjoint (b i).edges R) →
    (∑ i, (b i).verts.card) ≤ 8*(peakUnion b).card → R.card ≤ U.card*T^4 →
    ∀ p : PairCompression R U b (T^8) (T^9900) (T^128),
    ∀ q : Packing p.newEdges,
    ∃ z : Packing ((univ.biUnion (fun i ↦ (b i).edges)) ∪ R),
      z.size ≤ q.size + C*(peakUnion b).card + U.card/T
end Erdos184.Local
