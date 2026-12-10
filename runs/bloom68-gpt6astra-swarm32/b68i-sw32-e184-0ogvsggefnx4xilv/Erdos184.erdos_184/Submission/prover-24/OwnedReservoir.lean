import Submission.OwnedDegreeBins
import Submission.OwnedSpokeScalesHigher
import Submission.OwnedSpokeSamplingFamily
import Submission.OwnedOrientation23

/-!
# Actual owned reservoirs with a linear combined budget

Every finite graph has original-edge ownership and pools indexed by its exact
positive degree bins for which the combined bad-owner degree cost and the three
weighted pool masses are at most four times the number of vertices. This includes
logarithmic profile powers up to four. All finite sampling, mean, exponential,
scale-summation, and bin-disjointness premises are discharged here.

Pools may overlap and their vertices may have any role elsewhere. Physical spoke
banks are the original ownership banks of `OwnedOrientation23`; this file does
not modify edges or assume a graph decomposition theorem.
-/

namespace OwnedReservoir

open OwnedSpokeScales OwnedDegreeBins OwnedOrientation23

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable section

/-- Failed original owners in bin `j`, measured by their actual physical bank. -/
def badOwners (O : Ownership G) (U : ℕ → Finset V) (j : ℕ) : Finset V :=
  (vertices (fun v => G.degree v) j).filter (fun v => (O.spokeBank v (U j)).card < 8 * reserve j)

/-- One combined cost, not one baseline payment per bin. -/
def cost (q : ℕ) (O : Ownership G) (U : ℕ → Finset V) : ℝ :=
  ∑ j ∈ positiveIndices (fun v => G.degree v),
    (poolPowerWeight q j * ((U j).card : ℝ) + ∑ v ∈ badOwners O U j, (G.degree v : ℝ))

lemma badOwners_subset (O : Ownership G) (U : ℕ → Finset V) (j : ℕ) :
    badOwners O U j ⊆ vertices (fun v => G.degree v) j := Finset.filter_subset _ _

lemma badOwners_disjoint (O : Ownership G) (U : ℕ → Finset V) {i j : ℕ} (h : i ≠ j) :
    Disjoint (badOwners O U i) (badOwners O U j) :=
  (vertices_disjoint (fun v => G.degree v) h).mono (badOwners_subset O U i) (badOwners_subset O U j)

lemma bank_large_of_not_bad (O : Ownership G) (U : ℕ → Finset V) {j : ℕ} {v : V}
    (hv : v ∈ vertices (fun v => G.degree v) j) (hgood : v ∉ badOwners O U j) :
    8 * reserve j ≤ (O.spokeBank v (U j)).card := by
  apply Nat.le_of_not_gt
  intro h
  exact hgood (Finset.mem_filter.mpr ⟨hv, h⟩)

/-- Pure finite existence for any fixed original ownership. -/
theorem exists_pools (O : Ownership G) {q : ℕ} (hq : q ≤ 4) :
    ∃ U : ℕ → Finset V,
      (∀ j, j ∉ positiveIndices (fun v => G.degree v) → U j = ∅) ∧
      cost q O U ≤ 4 * (Fintype.card V : ℝ) := by
  classical
  have hb (j : ℕ) (hj : j ∈ positiveIndices (fun v => G.degree v)) (v : V)
      (hv : v ∈ vertices (fun v => G.degree v) j) :
      2 * ((8 * reserve j : ℕ) : ℝ) ≤ density j * ((O.outNeighbors v).card : ℝ) ∧
      (G.degree v : ℝ) * Real.exp (-(density j * ((O.outNeighbors v).card : ℝ)) / 8) ≤ 1 := by
    have hjpos := (mem_positiveIndices (fun v => G.degree v) j).mp hj |>.2
    cases j with
    | zero => omega
    | succ j =>
      have hlo : degreeBound j < G.degree v := by
        simpa only [Nat.add_sub_cancel] using vertices_lower (fun v => G.degree v) hjpos hv
      have hhi := vertices_upper (fun v => G.degree v) hv
      have ho : G.degree v ≤ 2 * (O.outNeighbors v).card + 1 := by
        have hh := O.half_degree_le_card_outNeighbors v
        omega
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using owner_sampling_bounds hlo hhi ho
  obtain ⟨U, hU⟩ := OwnedSpokeSampling.exists_pools_finset_nat_disjoint
    (positiveIndices (fun v => G.degree v)) (vertices (fun v => G.degree v)) O.outNeighbors density
    (fun j => 8 * reserve j) (poolPowerWeight q) (fun v => (G.degree v : ℝ))
    (fun j _ => density_nonneg j) (fun j _ => density_le_one j)
    (fun j _ => poolPowerWeight_nonneg q j) (fun _ => Nat.cast_nonneg _)
    (fun j hj v hv => (hb j hj v hv).1)
    (fun _ _ _ _ hij => vertices_disjoint (fun v => G.degree v) hij)
    (fun j hj v hv => (hb j hj v hv).2)
  have hs : (∑ j ∈ positiveIndices (fun v => G.degree v), poolPowerWeight q j * density j) ≤ 3 := by
    simpa only [mul_comm] using
      sum_density_mul_poolPowerWeight_le_three hq (positiveIndices (fun v => G.degree v))
  have hc : cost q O U ≤ 4 * (Fintype.card V : ℝ) := by
    have he : cost q O U =
        ∑ j ∈ positiveIndices (fun v => G.degree v),
          (poolPowerWeight q j * ((U j).card : ℝ) +
            ∑ v ∈ (vertices (fun v => G.degree v) j).filter
              (fun v => (O.outNeighbors v ∩ U j).card < 8 * reserve j), (G.degree v : ℝ)) := by
      simp only [cost, badOwners, O.card_spokeBank]
    rw [he]
    apply hU.trans
    have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  let U' : ℕ → Finset V := fun j => if j ∈ positiveIndices (fun v => G.degree v) then U j else ∅
  refine ⟨U', ?_, ?_⟩
  · intro j hj
    simp only [U', hj, if_false]
  · have he : cost q O U' = cost q O U := by
      unfold cost
      apply Finset.sum_congr rfl
      intro j hj
      simp only [U', hj, if_true, badOwners]
    rw [he]
    exact hc

/-- A reservoir witness packages no decomposition or absorption assumptions. -/
structure Reservoir (q : ℕ) (O : Ownership G) where
  pool : ℕ → Finset V
  empty_off : ∀ j, j ∉ positiveIndices (fun v => G.degree v) → pool j = ∅
  budget : cost q O pool ≤ 4 * (Fintype.card V : ℝ)

theorem nonempty_reservoir (O : Ownership G) {q : ℕ} (hq : q ≤ 4) :
    Nonempty (Reservoir q O) := by
  obtain ⟨U, ho, hb⟩ := exists_pools O hq
  exact ⟨⟨U, ho, hb⟩⟩

/-- Unconditional graph-level existence, including empty vertex types. -/
theorem exists_owned_reservoir (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : q ≤ 4) : ∃ O : Ownership G, Nonempty (Reservoir q O) :=
  ⟨chooseOwnership G, nonempty_reservoir (chooseOwnership G) hq⟩

/-- The finite union of all bad original owners. -/
def badVertices (O : Ownership G) (U : ℕ → Finset V) : Finset V :=
  (positiveIndices (fun v => G.degree v)).biUnion (badOwners O U)

/-- The total weighted mass of the selected pools. -/
def poolMass (q : ℕ) (U : ℕ → Finset V) : ℝ :=
  ∑ j ∈ positiveIndices (fun v => G.degree v), poolPowerWeight q j * ((U j).card : ℝ)

omit [DecidableEq V] in
lemma poolMass_nonneg (q : ℕ) (U : ℕ → Finset V) : 0 ≤ poolMass (G := G) q U := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (poolPowerWeight_nonneg q j) (Nat.cast_nonneg _)

lemma cost_eq_poolMass_add_badDegree (q : ℕ) (O : Ownership G) (U : ℕ → Finset V) :
    cost q O U = poolMass (G := G) q U + ∑ v ∈ badVertices O U, (G.degree v : ℝ) := by
  have hd : ((positiveIndices (fun v => G.degree v) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (badOwners O U) := fun _ _ _ _ h => badOwners_disjoint O U h
  simp only [cost, poolMass, Finset.sum_add_distrib, badVertices, Finset.sum_biUnion hd]

namespace Reservoir

variable {q : ℕ} {O : Ownership G} (R : Reservoir q O)

lemma pool_zero : R.pool 0 = ∅ := by
  apply R.empty_off
  simp only [mem_positiveIndices, Nat.lt_irrefl, and_false, not_false_eq_true]

lemma combined_budget : poolMass (G := G) q R.pool +
    ∑ v ∈ badVertices O R.pool, (G.degree v : ℝ) ≤ 4 * (Fintype.card V : ℝ) := by
  rw [← cost_eq_poolMass_add_badDegree]
  exact R.budget

lemma badDegree_le_four_card :
    ∑ v ∈ badVertices O R.pool, (G.degree v : ℝ) ≤ 4 * (Fintype.card V : ℝ) := by
  have h := R.combined_budget
  have hp := poolMass_nonneg (G := G) q R.pool
  linarith

lemma poolMass_le_four_card : poolMass (G := G) q R.pool ≤ 4 * (Fintype.card V : ℝ) := by
  have h := R.combined_budget
  have hb : 0 ≤ ∑ v ∈ badVertices O R.pool, (G.degree v : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  linarith

lemma bank_large {j : ℕ} {v : V} (hv : v ∈ vertices (fun v => G.degree v) j)
    (hgood : v ∉ badVertices O R.pool) (hj : j ∈ positiveIndices (fun v => G.degree v)) :
    8 * reserve j ≤ (O.spokeBank v (R.pool j)).card := by
  apply bank_large_of_not_bad O R.pool hv
  intro hb
  exact hgood (Finset.mem_biUnion.mpr ⟨j, hj, hb⟩)

lemma badDegree_nat_le_four_card :
    ∑ v ∈ badVertices O R.pool, G.degree v ≤ 4 * Fintype.card V := by
  exact_mod_cast R.badDegree_le_four_card

lemma bank_large_of_positive (v : V) (hpos : 0 < rank (G.degree v))
    (hgood : v ∉ badVertices O R.pool) :
    8 * reserve (rank (G.degree v)) ≤
      (O.spokeBank v (R.pool (rank (G.degree v)))).card := by
  apply R.bank_large ((mem_vertices (fun v => G.degree v) _ v).mpr rfl) hgood
  exact (mem_positiveIndices (fun v => G.degree v) _).mpr
    ⟨(mem_indices (fun v => G.degree v) _).mpr ⟨v, rfl⟩, hpos⟩

/-- The original three weighted pool masses and the actual bad-owner degree cost,
    all controlled simultaneously by a single finite reservoir witness. -/
lemma expanded_budget :
    (∑ j ∈ positiveIndices (fun v => G.degree v),
      (R.pool j).card * (threshold j : ℝ) ^ 2) +
    (∑ j ∈ positiveIndices (fun v => G.degree v),
      (R.pool j).card * farPoolWeight j) +
    (∑ j ∈ positiveIndices (fun v => G.degree v),
      (R.pool j).card * profileFactor j ^ q) +
    (∑ v ∈ badVertices O R.pool, (G.degree v : ℝ)) ≤ 4 * (Fintype.card V : ℝ) := by
  have h := R.combined_budget
  simpa only [poolMass, poolPowerWeight, add_mul, Finset.sum_add_distrib, mul_comm] using h

end Reservoir

end

end OwnedReservoir
