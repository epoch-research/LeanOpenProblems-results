import Submission.FarExceptionProfile9
import Submission.OwnedDegreeBins
import Submission.OwnedBankScales

/-!
# Canonical far-exception graph and its quartic orientation profile

This is the graph-facing specialization of `FarExceptionProfile9` to the
canonical ORIGINAL-degree ranks and the natural scales used by the owned banks.
The eligible graph `B` may be any subgraph of `G`. Packet thresholds and ranks
remain frozen in `G`; in particular they are not recomputed in `B` or in a later
residual `Q`. Every such residual of the exceptional graph has an explicit genuine
orientation with quartic binary-length profile at most `(6561 / 8) * |V|`.

The arithmetic shift is an existing theorem, not an additional scale hypothesis.
No decomposition-existence theorem is used or claimed in this module.
-/

open scoped BigOperators

noncomputable section

namespace FarExceptionActual9

open FarExceptionPartition9

variable {V : Type*} [Fintype V]

open Classical in
/-- The rank always uses the degree in the original graph. -/
abbrev rank (G : SimpleGraph V) (v : V) : ℕ :=
  OwnedDegreeBins.rank (G.degree v)

/-- The bank scale is the shifted scale already covered by the packet theorem. -/
theorem degreeScale_eq_D (j : ℕ) :
    DegreeGapProfile.degreeScale (j + 18) = OwnedBankScales.D j :=
  DegreeGapProfile4.degreeScale_shift_eighteen j

open Classical in
/-- The canonical original-degree upper bound requires no external certificate. -/
theorem degree_le_D_rank (G : SimpleGraph V) (v : V) :
    G.degree v ≤ OwnedBankScales.D (rank G v) :=
  OwnedDegreeBins.le_degreeBound_rank (G.degree v)

open Classical in
/-- The graph of eligible far edges belonging to large original lower packets. -/
abbrev exceptions (G B : SimpleGraph V) : SimpleGraph V :=
  exceptionGraph G B (rank G) OwnedBankScales.D 6

open Classical in
/-- The high-to-low orientation of the eligible exceptional edges. -/
abbrev direction (G B : SimpleGraph V) : V → V → Prop :=
  exceptionDir G B (rank G) OwnedBankScales.D 6

/-- The canonical direction is asymmetric, irrespective of eligible-graph inclusion. -/
theorem direction_asymmetric (G B : SimpleGraph V) : (∀ v u, direction G B v u → ¬ direction G B u v) := by
  intro v u hvu
  exact exceptionDir_asymm G B (rank G) OwnedBankScales.D (by decide) hvu

@[simp] theorem exceptions_adj (G B : SimpleGraph V) (v u : V) :
    (exceptions G B).Adj v u ↔ direction G B v u ∨ direction G B u v := Iff.rfl

/-- Exceptional edges are actual eligible edges. -/
theorem exceptions_le (G B : SimpleGraph V) : exceptions G B ≤ B :=
  exceptionGraph_le G B (rank G) OwnedBankScales.D 6

/-- The high-to-low direction describes exactly the exceptional graph. -/
theorem fromRel_direction (G B : SimpleGraph V) :
    SimpleGraph.fromRel (direction G B) = exceptions G B := by
  ext v u
  rw [SimpleGraph.fromRel_adj, exceptions_adj]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact h.1.ne
    · exact h.1.ne.symm

open Classical in
/-- Actual canonical exceptional outdegrees have a uniform linear quartic charge. -/
theorem direction_profile {G B : SimpleGraph V} (hBG : B ≤ G) :
    (∑ v : V, (Nat.size (Finset.univ.filter (direction G B v)).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V := by
  have hD : (fun j ↦ DegreeGapProfile.degreeScale (j + 18)) = OwnedBankScales.D :=
    funext degreeScale_eq_D
  have hd : ∀ v, G.degree v ≤ DegreeGapProfile.degreeScale (rank G v + 18) := by
    intro v
    rw [degreeScale_eq_D]
    exact degree_le_D_rank G v
  have hp := FarExceptionProfile9.exception_outdegree_profile_ranks
    hBG (rank G) (fun j ↦ j + 18) 6 hd
  rw [hD] at hp
  exact hp

/-- Restrict the canonical direction to the actual residual graph `Q`. -/
def residualDir (G B Q : SimpleGraph V) (v u : V) : Prop :=
  Q.Adj v u ∧ direction G B v u

@[simp] theorem residualDir_iff (G B Q : SimpleGraph V) (v u : V) :
    residualDir G B Q v u ↔ Q.Adj v u ∧ direction G B v u := Iff.rfl

/-- Even an arbitrary restriction of the exception direction is asymmetric. -/
theorem residualDir_asymmetric (G B Q : SimpleGraph V) :
    (∀ v u, residualDir G B Q v u → ¬ residualDir G B Q u v) := by
  intro v u hvu huv
  exact direction_asymmetric G B v u hvu.2 huv.2

/-- If `Q` is a residual of the exception graph, the restricted direction orients every edge. -/
theorem residual_adj_iff {G B Q : SimpleGraph V} (hQ : Q ≤ exceptions G B) (v u : V) :
    Q.Adj v u ↔ residualDir G B Q v u ∨ residualDir G B Q u v := by
  constructor
  · intro h
    rcases (exceptions_adj G B v u).1 (hQ h) with hd | hd
    · exact Or.inl ⟨h, hd⟩
    · exact Or.inr ⟨Q.adj_symm h, hd⟩
  · rintro (h | h)
    · exact h.1
    · exact Q.adj_symm h.1

/-- Exact native graph identity for every actual residual of the exception graph. -/
theorem fromRel_residualDir {G B Q : SimpleGraph V} (hQ : Q ≤ exceptions G B) :
    SimpleGraph.fromRel (residualDir G B Q) = Q := by
  ext v u
  rw [SimpleGraph.fromRel_adj, ← residual_adj_iff hQ]
  exact and_iff_right_of_imp SimpleGraph.Adj.ne

open Classical in
/-- Restricting the actual exception direction cannot increase its quartic profile. -/
theorem residualDir_profile {G B : SimpleGraph V} (hBG : B ≤ G) (Q : SimpleGraph V) :
    (∑ v : V, (Nat.size (Finset.univ.filter (residualDir G B Q v)).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V := by
  refine (FarExceptionProfile9.residual_exception_profile_le
    G B (rank G) OwnedBankScales.D 6 (residualDir G B Q) (fun _ _ h ↦ h.2)).trans ?_
  exact direction_profile hBG

open Classical in
/-- An actual residual has a genuine cheap orientation with no rank, scale, packet,
or degree-cap premises. The only hypotheses are the intended graph inclusions. -/
theorem residual_orientation_profile {G B Q : SimpleGraph V}
    (hBG : B ≤ G) (hQ : Q ≤ exceptions G B) :
    ∃ R : V → V → Prop,
      (∀ v u, R v u → ¬ R u v) ∧
      (∀ v u, Q.Adj v u ↔ R v u ∨ R u v) ∧
      SimpleGraph.fromRel R = Q ∧
      (∑ v : V, (Nat.size (Finset.univ.filter (R v)).card : ℝ) ^ 4) ≤
        (6561 / 8 : ℝ) * Fintype.card V :=
  ⟨residualDir G B Q, residualDir_asymmetric G B Q, residual_adj_iff hQ,
    fromRel_residualDir hQ, residualDir_profile hBG Q⟩

open Classical in
/-- The entire actual canonical exception graph has a genuine cheap orientation. -/
theorem exceptions_orientation_profile {G B : SimpleGraph V} (hBG : B ≤ G) :
    ∃ R : V → V → Prop,
      (∀ v u, R v u → ¬ R u v) ∧
      (∀ v u, (exceptions G B).Adj v u ↔ R v u ∨ R u v) ∧
      SimpleGraph.fromRel R = exceptions G B ∧
      (∑ v : V, (Nat.size (Finset.univ.filter (R v)).card : ℝ) ^ 4) ≤
        (6561 / 8 : ℝ) * Fintype.card V :=
  ⟨direction G B, direction_asymmetric G B, exceptions_adj G B,
    fromRel_direction G B, direction_profile hBG⟩

end FarExceptionActual9
