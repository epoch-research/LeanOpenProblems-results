import Submission.OwnedReservoir
import Submission.OwnedBankScales

/-!
# The canonical far-pool budget

The single reservoir witness already pays every far-pool weight. This file
extracts the natural-valued budget over an arbitrary finite set of indices;
there is no rank-set or pool-support premise for the caller to discharge.
The far absorption count `3*n + 40*farMass` is therefore at most `163*n`.
-/

open scoped BigOperators

namespace FarPoolBudget1

open OwnedSpokeScales OwnedDegreeBins

lemma farPoolWeight_le_poolPowerWeight (q j : ℕ) :
    farPoolWeight j ≤ poolPowerWeight q j := by
  have ht : 0 ≤ (threshold j : ℝ) ^ 2 := sq_nonneg _
  have hp : 0 ≤ profileFactor j ^ q := pow_nonneg (profileFactor_nonneg j) q
  unfold poolPowerWeight
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {O : OwnedOrientation23.Ownership G}

/-- Every finite selection of far-pool charges is paid by the same reservoir. -/
theorem sum_farPoolWeight_le_four_card (R : OwnedReservoir.Reservoir q O)
    (js : Finset ℕ) :
    (∑ j ∈ js, ((R.pool j).card : ℝ) * farPoolWeight j) ≤
      4 * (Fintype.card V : ℝ) := by
  classical
  let K := positiveIndices (fun v => G.degree v)
  let f : ℕ → ℝ := fun j => ((R.pool j).card : ℝ) * farPoolWeight j
  have hzero (j : ℕ) (hj : j ∉ K) : f j = 0 := by
    simp only [f, R.empty_off j hj, Finset.card_empty, Nat.cast_zero, zero_mul]
  have hsubset : ∑ j ∈ js, f j = ∑ j ∈ js ∩ K, f j := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hnot
    exact hzero j (fun hjK => hnot (Finset.mem_inter.mpr ⟨hj, hjK⟩))
  calc
    (∑ j ∈ js, ((R.pool j).card : ℝ) * farPoolWeight j) =
        ∑ j ∈ js ∩ K, f j := hsubset
    _ ≤ ∑ j ∈ K, f j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      intro j _ _
      exact mul_nonneg (Nat.cast_nonneg _) (farPoolWeight_nonneg j)
    _ ≤ OwnedReservoir.poolMass (G := G) q R.pool := by
      unfold OwnedReservoir.poolMass
      apply Finset.sum_le_sum
      intro j _
      dsimp [f]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (farPoolWeight_le_poolPowerWeight q j) (Nat.cast_nonneg (R.pool j).card)
    _ ≤ 4 * (Fintype.card V : ℝ) := R.poolMass_le_four_card

/-- This is the literal filtered natural-scale sum used by far absorption,
viewed in the reals. Pools outside canonical positive bins vanish internally. -/
theorem sum_far_cost_real_le_four_card (R : OwnedReservoir.Reservoir q O)
    (js : Finset ℕ) :
    (∑ j ∈ js.filter (fun j => 6 ≤ j),
      ((R.pool j).card : ℝ) * (OwnedBankScales.D (j - 6) : ℝ) ^ 2) ≤
      4 * (Fintype.card V : ℝ) := by
  have he : (∑ j ∈ js.filter (fun j => 6 ≤ j),
      ((R.pool j).card : ℝ) * (OwnedBankScales.D (j - 6) : ℝ) ^ 2) =
      ∑ j ∈ js, ((R.pool j).card : ℝ) * farPoolWeight j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 6 ≤ j
    · simp only [hj, if_true, farPoolWeight]
      rfl
    · simp only [hj, if_false, farPoolWeight, mul_zero]
  rw [he]
  exact sum_farPoolWeight_le_four_card R js

/-- Exact natural budget for the far root, with arbitrary finite index set. -/
theorem sum_far_cost_nat_le_four_card (R : OwnedReservoir.Reservoir q O)
    (js : Finset ℕ) :
    (∑ j ∈ js.filter (fun j => 6 ≤ j),
      (R.pool j).card * OwnedBankScales.D (j - 6) ^ 2) ≤
      4 * Fintype.card V := by
  exact_mod_cast sum_far_cost_real_le_four_card R js

/-- Discharge the final numerical far-phase count without further graph inputs. -/
theorem far_count_le (R : OwnedReservoir.Reservoir q O)
    (js : Finset ℕ) {m : ℕ}
    (hm : m ≤ 3 * Fintype.card V + 40 *
      ∑ j ∈ js.filter (fun j => 6 ≤ j),
        (R.pool j).card * OwnedBankScales.D (j - 6) ^ 2) :
    m ≤ 163 * Fintype.card V := by
  have hb := sum_far_cost_nat_le_four_card R js
  omega

end FarPoolBudget1
