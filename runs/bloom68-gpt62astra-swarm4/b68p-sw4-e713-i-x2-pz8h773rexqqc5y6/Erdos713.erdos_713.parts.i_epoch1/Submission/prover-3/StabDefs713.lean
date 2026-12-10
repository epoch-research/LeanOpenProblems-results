import FormalConjecturesUtil

/-! # Notation and stability certificates for ordinary graphs -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos713.Stab
variable {V : Type*} [Fintype V]
noncomputable abbrev N (G : SimpleGraph V) (v : V) : Finset V := G.neighborFinset v
noncomputable abbrev nr (V : Type*) [Fintype V] : ℝ := Fintype.card V
noncomputable abbrev d (G : SimpleGraph V) (v : V) : ℝ := (N G v).card
noncomputable abbrev codeg (G : SimpleGraph V) (x y : V) : ℝ := ((N G x) ∩ (N G y)).card
noncomputable abbrev flags (G : SimpleGraph V) : ℝ := ∑ v, d G v
noncomputable abbrev a (G : SimpleGraph V) (L : V → Finset V) (v x : V) : ℝ := ((N G x) ∩ L v).card
noncomputable abbrev dist (G : SimpleGraph V) (v w : V) : ℝ := ((N G v \ N G w).card:ℝ) + (N G w \ N G v).card
noncomputable abbrev bad (G : SimpleGraph V) (L : V → Finset V) : ℝ :=
  ∑ v, ∑ x ∈ N G v, (((N G v).filter fun y => x≠y ∧ ¬ N G x ∩ N G y ⊆ L v).card : ℝ)
noncomputable abbrev Q (G : SimpleGraph V) (L : V → Finset V) : ℝ :=
  ∑ v, d G v * ∑ x ∈ N G v, 1 / a G L v x
noncomputable abbrev smallPairs (G : SimpleGraph V) (b : ℝ) : ℝ :=
  ((univ : Finset (V × V)).filter (fun p => codeg G p.1 p.2 < b)).card
noncomputable abbrev capDev (G : SimpleGraph V) (L : V → Finset V) (R : ℝ) : ℝ :=
  ∑ v, ∑ x ∈ N G v, |a G L v x / R - 1|
noncomputable abbrev loss (G : SimpleGraph V) (L : V → Finset V) : ℝ :=
  ∑ v, ∑ x ∈ N G v, ∑ y ∈ N G v, ((((N G x) ∩ L v) \ N G y).card : ℝ)
noncomputable abbrev ball (G : SimpleGraph V) (v : V) (s : ℝ) : Finset V :=
  univ.filter fun w => dist G v w ≤ s
structure Caps (G : SimpleGraph V) (L : V → Finset V) (R D ζ : ℝ) : Prop where
  self_mem : ∀ v, v ∈ L v
  heavy : ∀ v w, D / 2 ≤ codeg G v w → w ∈ L v
  sum_le : ∀ v x, G.Adj v x → a G L v x + a G L x v ≤ 2*R
  bad_le : bad G L ≤ ζ * (nr V)^2
structure Blocks (G : SimpleGraph V) (B : Finset (Finset V)) (R D ε : ℝ) : Prop where
  disjoint : (B : Set (Finset V)).PairwiseDisjoint id
  coverage : (1-ε)*nr V ≤ ((B.biUnion id).card : ℝ)
  size_lo : ∀ U ∈ B, (1-ε)*R ≤ (U.card : ℝ)
  size_hi : ∀ U ∈ B, (U.card : ℝ) ≤ (1+ε)*R
  diameter : ∀ U ∈ B, ∀ v ∈ U, ∀ w ∈ U, dist G v w ≤ ε*D
  deg_lo : ∀ U ∈ B, ∀ v ∈ U, (1-ε)*D ≤ d G v
  deg_hi : ∀ v, d G v ≤ (1+ε)*D
  flag_lo : (1-ε)*nr V*D ≤ flags G
  pair_hi : smallPairs G ((1-ε)*R) ≤ ε * (nr V)^2
end Erdos713.Stab
