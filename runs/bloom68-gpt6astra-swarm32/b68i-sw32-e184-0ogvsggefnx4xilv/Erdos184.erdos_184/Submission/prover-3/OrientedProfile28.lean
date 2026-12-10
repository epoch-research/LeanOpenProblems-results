import Submission.OrientedProfile28.Up
import Submission.OrientedProfile28.Down

/-!
# Unconditional arbitrary-orientation cubic and quartic profiles

Every finite simple graph with any actual orientation has an exact finite
edge decomposition into connected 2-regular subgraphs and single edges,
with at most

`(OnlinePairing.cycleBudget + 1) * |V| + 1024 * ∑ v, (Nat.size (outDegree R v))^3`

pieces. The quartic profile follows immediately, and both versions admit
frozen upper caps on the actual outgoing degrees. The rank at zero is zero;
incoming degrees and acyclicity play no role.

The stronger coefficient 260 is also exposed. All support transports are
injective and edge-surjective, and finite unions are exactly edge-disjoint.
The bipartite and density inputs are proved imported theorems, not hypotheses.
This supporting profile bound is not a uniform linear Erdős–Gallai bound.
-/

namespace OrientedProfile28

open SimpleGraph
open scoped BigOperators Classical

universe u

variable {V : Type u} [Fintype V]

/-- Integer rank squares are bounded by cubes, including at zero. -/
theorem sq_le_cube (r : ℕ) : r ^ 2 ≤ r ^ 3 := by
  by_cases hr : r = 0
  · simp [hr]
  · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (by decide)

/-- Integer rank cubes are bounded by fourth powers, including at zero. -/
theorem cube_le_fourth (r : ℕ) : r ^ 3 ≤ r ^ 4 := by
  by_cases hr : r = 0
  · simp [hr]
  · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (by decide)

/-- The exact UP/DOWN assembly already gives cubic coefficient 260. -/
theorem paid_cubic_sharp {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        260 * ∑ v, (Nat.size (outDegree R v)) ^ 3) := by
  have hp := (paid_upPart h).union (paid_downPart h) (parts_disjoint h)
  rw [parts_sup h] at hp
  apply hp.mono
  have hs : (∑ v, rank R v ^ 2) ≤ ∑ v, rank R v ^ 3 :=
    Finset.sum_le_sum (fun v _ => sq_le_cube _)
  change 4 * (∑ v, rank R v ^ 2) +
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V + 256 * ∑ v, rank R v ^ 3) ≤
    (OnlinePairing.cycleBudget + 1) * Fintype.card V + 260 * ∑ v, rank R v ^ 3
  omega

/-- Cubic profile for an actual orientation, with a deliberately loose absolute coefficient. -/
theorem paid_cubic_of_orientation {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (outDegree R v)) ^ 3) := by
  apply (paid_cubic_sharp h).mono
  omega

/-- **Unconditional relation interface, cubic profile.**
The relation covers exactly the graph edges and chooses only one direction.
It may contain directed cycles; no degree lower bound or nonempty type is required. -/
theorem paid_cubic (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (hAsymm : ∀ u v, R u v → ¬ R v u) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (outDegree R v)) ^ 3) :=
  paid_cubic_of_orientation ⟨hR, hAsymm⟩

/-- Quartic profile for the same actual orientation, with no change in constants. -/
theorem paid_quartic_of_orientation {G : SimpleGraph V} {R : V → V → Prop}
    (h : IsOrientation G R) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (outDegree R v)) ^ 4) := by
  apply (paid_cubic_of_orientation h).mono
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum (fun v _ => cube_le_fourth _)

/-- **Unconditional relation interface, quartic profile (OP4).** -/
theorem paid_quartic (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (hAsymm : ∀ u v, R u v → ¬ R v u) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (outDegree R v)) ^ 4) :=
  paid_quartic_of_orientation ⟨hR, hAsymm⟩

/-- Frozen outgoing-degree upper caps may replace the actual outgoing degrees. -/
theorem paid_cubic_of_outDegree_le (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (hAsymm : ∀ u v, R u v → ¬ R v u)
    (D : V → ℕ) (hD : ∀ v, outDegree R v ≤ D v) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (D v)) ^ 3) := by
  apply (paid_cubic G R hR hAsymm).mono
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum (fun v _ => Nat.pow_le_pow_left (Nat.size_le_size (hD v)) 3)

/-- Frozen-cap version of the quartic profile. Zero caps retain exactly zero weight. -/
theorem paid_quartic_of_outDegree_le (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (hAsymm : ∀ u v, R u v → ¬ R v u)
    (D : V → ℕ) (hD : ∀ v, outDegree R v ≤ D v) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (D v)) ^ 4) := by
  apply (paid_quartic G R hR hAsymm).mono
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum (fun v _ => Nat.pow_le_pow_left (Nat.size_le_size (hD v)) 4)

/-- Explicit exact finite cycle-and-edge decomposition for the cubic profile. -/
theorem exists_decomposition_cubic (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (hAsymm : ∀ u v, R u v → ¬ R v u) :
    ∃ P : Finset G.Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition P ∧
      P.card ≤ (OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (outDegree R v)) ^ 3 :=
  paid_cubic G R hR hAsymm

/-- Explicit exact finite cycle-and-edge decomposition for the quartic profile. -/
theorem exists_decomposition_quartic (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ u v, G.Adj u v ↔ R u v ∨ R v u)
    (hAsymm : ∀ u v, R u v → ¬ R v u) :
    ∃ P : Finset G.Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition P ∧
      P.card ≤ (OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, (Nat.size (outDegree R v)) ^ 4 :=
  paid_quartic G R hR hAsymm

/-- One pair of absolute constants works for every finite type, graph and orientation. -/
theorem exists_absolute_constants_cubic :
    ∃ A B : ℕ, ∀ (W : Type u) [Fintype W] (G : SimpleGraph W) (R : W → W → Prop),
      (∀ u v, G.Adj u v ↔ R u v ∨ R v u) →
      (∀ u v, R u v → ¬ R v u) →
      OnlinePairing.Paid G (A * Fintype.card W + B * ∑ v, (Nat.size (outDegree R v)) ^ 3) := by
  refine ⟨OnlinePairing.cycleBudget + 1, 1024, ?_⟩
  intro W _ G R hR hA
  exact paid_cubic G R hR hA

/-- The same absolute constants give the requested OP4 profile. -/
theorem exists_absolute_constants_quartic :
    ∃ A B : ℕ, ∀ (W : Type u) [Fintype W] (G : SimpleGraph W) (R : W → W → Prop),
      (∀ u v, G.Adj u v ↔ R u v ∨ R v u) →
      (∀ u v, R u v → ¬ R v u) →
      OnlinePairing.Paid G (A * Fintype.card W + B * ∑ v, (Nat.size (outDegree R v)) ^ 4) := by
  refine ⟨OnlinePairing.cycleBudget + 1, 1024, ?_⟩
  intro W _ G R hR hA
  exact paid_quartic G R hR hA

end OrientedProfile28
