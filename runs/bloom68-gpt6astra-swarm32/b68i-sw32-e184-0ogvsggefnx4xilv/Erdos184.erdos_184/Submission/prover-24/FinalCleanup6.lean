import Submission.FinalResidualProfiles6
import Submission.OrientedProfile28

/-!
# One native cleanup of the actual final residual

The orientation and quartic profile of the actual far exceptions, parked
comparable edges, and unused owned spokes are supplied by
`FinalResidualProfiles6`.  This module applies the unconditional OP4 theorem
ONCE to their whole final residual.  Its conclusion is the native finite
cycle/edge decomposition required by `GlobalDecomposition26.exists_finish_bound`.
There is no residual-cleanup, OP, or decomposition-existence oracle premise.
The global producer must still supply its actual batch and physical edge ledger.
-/

namespace FinalCleanup6

open scoped BigOperators
open SimpleGraph GlobalDecomposition26

universe u v

/-- A fixed natural cleanup slope, independent of all graph and vertex data. -/
noncomputable def cleanupBudget : ℕ := OnlinePairing.cycleBudget + 2435424257

/-- The same absolute slope in the real-valued final assembly interface. -/
noncomputable def cleanupConstant : ℝ := cleanupBudget

theorem cleanupConstant_nonneg : 0 ≤ cleanupConstant := by
  exact Nat.cast_nonneg _

/-- Exact arithmetic for the one profile call. -/
theorem cleanupBudget_eq :
    cleanupBudget = OnlinePairing.cycleBudget + 1 + 1024 * 2378344 := by
  unfold cleanupBudget
  omega

open Classical in
/-- Apply the actual unconditional OP4 result to finite outgoing-neighbor data.
This uses the supplied orientation itself, not an unrelated chosen orientation. -/
theorem exists_decomposition_of_profile {V : Type u} [Fintype V]
    (R : SimpleGraph V) (N : V → Finset V) (c : ℕ)
    (hN : OrientationUnionProfile.IsOrientation R N)
    (hp : (∑ v, (Nat.size ((N v).card) : ℝ) ^ 4) ≤
      (c : ℝ) * Fintype.card V) :
    ∃ D : Finset R.Subgraph, (∀ H ∈ D, Good H.coe) ∧ IsDecomposition R D ∧
      D.card ≤ (OnlinePairing.cycleBudget + 1 + 1024 * c) * Fintype.card V := by
  classical
  let P : V → V → Prop := fun u v => v ∈ N u
  have hdegree : ∀ v, OrientedProfile28.outDegree P v = (N v).card := by
    intro v
    simp [OrientedProfile28.outDegree, OrientedProfile28.outNeighbors, P]
  have hpnat : (∑ v, (Nat.size ((N v).card)) ^ 4) ≤ c * Fintype.card V := by
    exact_mod_cast hp
  obtain ⟨D, hgood, hD, hcard⟩ :=
    OrientedProfile28.exists_decomposition_quartic R P hN.1 hN.2
  have hgood' : ∀ H ∈ D, Good H.coe := by
    simpa only [Good, SimpleGraph.IsRegularOfDegree, SimpleGraph.degree,
      SimpleGraph.neighborFinset, SimpleGraph.edgeFinset,
      ← Set.ncard_eq_toFinset_card'] using hgood
  refine ⟨D, hgood', hD, ?_⟩
  simp only [hdegree] at hcard
  calc
    D.card ≤ (OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * ∑ v, Nat.size ((N v).card) ^ 4 := hcard
    _ ≤ (OnlinePairing.cycleBudget + 1) * Fintype.card V +
        1024 * (c * Fintype.card V) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 1024 hpnat) _
    _ = (OnlinePairing.cycleBudget + 1 + 1024 * c) * Fintype.card V := by ring

section Actual

variable {V : Type u} [Fintype V] [DecidableEq V]
  {I : Type v} [Fintype I]
  {G B : SimpleGraph V} [DecidableRel G.Adj]
  {O : OwnedOrientation23.Ownership G}
  {H : I → G.Subgraph} {q : I → ℕ} {K : ℝ}

open Classical in
/-- Actual native cleanup, with an exact natural linear budget, for every
residual of the three physical components.  All component profiles and OP4 are
proved dependencies; only the actual construction's edge ledger is supplied. -/
theorem exists_cleanup_nat (res : OwnedReservoir.Reservoir 4 O)
    (batch : ComparablePreprocessing.Batch H q K) (Q R : SimpleGraph V)
    (hBG : B ≤ G) (hQ : Q ≤ OwnedReservoirProfile.reservedGraph res)
    (hsupport : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V)
    (hXY : Disjoint (FarExceptionActual9.exceptions G B).edgeSet batch.parked.edgeSet)
    (hXQ : Disjoint (FarExceptionActual9.exceptions G B).edgeSet Q.edgeSet)
    (hYQ : Disjoint batch.parked.edgeSet Q.edgeSet)
    (hR : R ≤ (FarExceptionActual9.exceptions G B ⊔ batch.parked) ⊔ Q) :
    ∃ D : Finset R.Subgraph, (∀ J ∈ D, Good J.coe) ∧ IsDecomposition R D ∧
      D.card ≤ cleanupBudget * Fintype.card V := by
  obtain ⟨N, hN, hp⟩ := FinalResidualProfiles6.mainFinalCleanup6
    res batch Q R hBG hQ hsupport hXY hXQ hYQ hR
  simpa only [cleanupBudget_eq] using exists_decomposition_of_profile R N 2378344 hN hp

open Classical in
/-- The exact real-budget cleanup endpoint consumed by the native final-family
assembly.  `res` is the SAME quartic reservoir used by the construction. -/
theorem exists_cleanup (res : OwnedReservoir.Reservoir 4 O)
    (batch : ComparablePreprocessing.Batch H q K) (Q R : SimpleGraph V)
    (hBG : B ≤ G) (hQ : Q ≤ OwnedReservoirProfile.reservedGraph res)
    (hsupport : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V)
    (hXY : Disjoint (FarExceptionActual9.exceptions G B).edgeSet batch.parked.edgeSet)
    (hXQ : Disjoint (FarExceptionActual9.exceptions G B).edgeSet Q.edgeSet)
    (hYQ : Disjoint batch.parked.edgeSet Q.edgeSet)
    (hR : R ≤ (FarExceptionActual9.exceptions G B ⊔ batch.parked) ⊔ Q) :
    ∃ D : Finset R.Subgraph, (∀ J ∈ D, Good J.coe) ∧ IsDecomposition R D ∧
      (D.card : ℝ) ≤ cleanupConstant * Fintype.card V := by
  obtain ⟨D, hgood, hD, hcard⟩ := exists_cleanup_nat
    res batch Q R hBG hQ hsupport hXY hXQ hYQ hR
  refine ⟨D, hgood, hD, ?_⟩
  unfold cleanupConstant
  exact_mod_cast hcard

open Classical in
/-- Native cleanup after an arbitrary permanent spoke-use ledger.  No spent-cap
hypothesis is required for unused-spoke profiling or for this final cleanup. -/
theorem exists_cleanup_unused_nat (res : OwnedReservoir.Reservoir 4 O)
    (batch : ComparablePreprocessing.Batch H q K) (used : Finset (Sym2 V))
    (R : SimpleGraph V) (hBG : B ≤ G)
    (hsupport : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V)
    (hXY : Disjoint (FarExceptionActual9.exceptions G B).edgeSet batch.parked.edgeSet)
    (hXQ : Disjoint (FarExceptionActual9.exceptions G B).edgeSet
      (OwnedReservoirProfile.unusedGraph res used).edgeSet)
    (hYQ : Disjoint batch.parked.edgeSet (OwnedReservoirProfile.unusedGraph res used).edgeSet)
    (hR : R ≤ (FarExceptionActual9.exceptions G B ⊔ batch.parked) ⊔
      OwnedReservoirProfile.unusedGraph res used) :
    ∃ D : Finset R.Subgraph, (∀ J ∈ D, Good J.coe) ∧ IsDecomposition R D ∧
      D.card ≤ cleanupBudget * Fintype.card V := by
  obtain ⟨N, hN, hp⟩ := FinalResidualProfiles6.mainFinalCleanup6_unused
    res batch used R hBG hsupport hXY hXQ hYQ hR
  simpa only [cleanupBudget_eq] using exists_decomposition_of_profile R N 2378344 hN hp

open Classical in
/-- Final unused-spoke version in precisely the real-budget form needed by
`GlobalDecomposition26.exists_finish_bound`; no cleanup existence is assumed. -/
theorem exists_cleanup_unused (res : OwnedReservoir.Reservoir 4 O)
    (batch : ComparablePreprocessing.Batch H q K) (used : Finset (Sym2 V))
    (R : SimpleGraph V) (hBG : B ≤ G)
    (hsupport : (∑ j, Fintype.card (H j).verts) ≤ 6 * Fintype.card V)
    (hXY : Disjoint (FarExceptionActual9.exceptions G B).edgeSet batch.parked.edgeSet)
    (hXQ : Disjoint (FarExceptionActual9.exceptions G B).edgeSet
      (OwnedReservoirProfile.unusedGraph res used).edgeSet)
    (hYQ : Disjoint batch.parked.edgeSet (OwnedReservoirProfile.unusedGraph res used).edgeSet)
    (hR : R ≤ (FarExceptionActual9.exceptions G B ⊔ batch.parked) ⊔
      OwnedReservoirProfile.unusedGraph res used) :
    ∃ D : Finset R.Subgraph, (∀ J ∈ D, Good J.coe) ∧ IsDecomposition R D ∧
      (D.card : ℝ) ≤ cleanupConstant * Fintype.card V := by
  obtain ⟨D, hgood, hD, hcard⟩ := exists_cleanup_unused_nat
    res batch used R hBG hsupport hXY hXQ hYQ hR
  refine ⟨D, hgood, hD, ?_⟩
  unfold cleanupConstant
  exact_mod_cast hcard

end Actual

end FinalCleanup6
