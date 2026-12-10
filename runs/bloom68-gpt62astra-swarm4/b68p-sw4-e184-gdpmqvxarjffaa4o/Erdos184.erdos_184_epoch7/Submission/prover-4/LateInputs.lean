import Submission.HighReserve
import Submission.HighPhaseDefs
import Submission.PoolBridge

/-! # Inputs from the early (low and star) stages of the local elimination -/

namespace EG.High

open Finset SimpleGraph
open scoped Classical

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}

/-- Information about the fixed color split and pool sizes required by the two main stages. -/
structure LatePalette (G : SimpleGraph V) (lab : V → K) (L : Finset K) (r : ℕ)
    (d : Pools.Data G lab L (r^400) (r^416)) (S A R₀ R₁ : Finset V)
    (St : ℕ → Finset (Sym2 V) → Prop) : Prop where
  scale : 64 ≤ r
  size : Fintype.card V ≤ r^1001
  parts : L.card ≤ r^7
  sel₀ : Disjoint S R₀
  sel₁ : Disjoint S R₁
  sides : Disjoint R₀ R₁
  first_side : Disjoint A R₁
  primaryMass : ∀ t ∈ Pools.pairTypes L,
    20*(Pools.touch S (Pools.undir (d.ord t))).card ≤ (Pools.undir (d.ord t)).card
  reserveMass : ∀ R ∈ ({R₀,R₁} : Finset (Finset V)), ∀ t ∈ Pools.pairTypes L,
    (Pools.undir (d.ord t)).card ≤ 10 * (Pools.both R (Pools.undir (d.ord t))).card
  route₀ : BatchOracle.{u,v,u} G lab L R₀ r St
  route₁ : BatchOracle.{u,v,u} G lab L R₁ r St

/-- All pre-spent packets avoid the later auxiliary edges by one of two explicit reasons.
The booked edges are fresh at the time the ports are chosen. -/
structure EarlySpend (G : SimpleGraph V) (lab : V → K) (S R₀ R₁ : Finset V) (r : ℕ)
    (St : ℕ → Finset (Sym2 V) → Prop) (lo star : Finset (Finset (Sym2 V))) where
  used : Finset (Sym2 V)
  ports : PortSystem S R₀ (availablePorts G lab R₀ used) (r^100)
  booked : St 2 (used ∪ ports.reserved)
  low_avoid : ∀ e ∈ packed lo, ∀ z ∈ e, z ∉ R₀ ∧ z ∉ R₁
  star_owner : ∀ e ∈ packed star, ((∃ z ∈ e, z ∈ S) ∧ ¬(Sym2.map lab e).IsDiag) ∨
    (e ∈ used ∧ (Sym2.map lab e).IsDiag)

end EG.High
