import Mathlib

/-!
# Load balancing for balanced-factor extraction

`exists_assignment_near_mean` partitions an actual list of nonnegative
weights into finitely many bins, with each bin's load within the maximum
single weight of the mean.  Apply it to logarithms of prime factors to
justify the balancing step in `Research/Erdos821.md`.  The prime-density
endpoint itself is not asserted here.
-/

namespace Erdos821Balance
open Finset

def addWeight {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) (w : ℝ) : ι → ℝ :=
  fun j => if j = i then x j + w else x j

/-- Adding an element of weight at most `C` to a least-loaded bin preserves
pairwise spread at most `C`. No probabilistic assumption is used. -/
theorem add_to_min_preserves_spread {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (w C : ℝ) (hw0 : 0 ≤ w) (hwC : w ≤ C)
    (hmin : ∀ j, x i ≤ x j) (hspread : ∀ j k, x j ≤ x k + C) :
    ∀ j k, addWeight x i w j ≤ addWeight x i w k + C := by
  intro j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j; subst k
    simp only [addWeight, ↓reduceIte]
    linarith
  · subst j
    simp only [addWeight, ↓reduceIte, hk]
    have h := hmin k
    linarith
  · subst k
    simp only [addWeight, hj, ↓reduceIte]
    have h := hspread j i
    linarith
  · simp only [addWeight, hj, hk, ↓reduceIte]
    exact hspread j k

/-- If every pair of bin loads differs by at most `C`, each load is within
`C` of the average. -/
theorem spread_bounds_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (C : ℝ) (hspread : ∀ j k, x j ≤ x k + C) :
    ∀ i, |x i - (∑ j, x j) / (Fintype.card ι : ℝ)| ≤ C := by
  classical
  intro i
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hlo : (∑ j : ι, (x i - C)) ≤ ∑ j : ι, x j := by
    apply Finset.sum_le_sum
    intro j hj
    have h := hspread i j
    linarith
  have hhi : (∑ j : ι, x j) ≤ ∑ j : ι, (x i + C) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hspread j i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlo hhi
  have hlo' : x i - C ≤ (∑ j, x j) / (Fintype.card ι : ℝ) := by
    apply (le_div_iff₀ hcard).mpr
    nlinarith
  have hhi' : (∑ j, x j) / (Fintype.card ι : ℝ) ≤ x i + C := by
    apply (div_le_iff₀ hcard).mpr
    nlinarith
  apply abs_le.mpr
  constructor <;> linarith


/-- The load in bin `i` of an actual list of assigned weights. -/
def binLoad {ι : Type*} [DecidableEq ι] (assigned : List (ι × ℝ)) (i : ι) : ℝ :=
  (assigned.map (fun iw => if iw.1 = i then iw.2 else 0)).sum

lemma binLoad_cons {ι : Type*} [DecidableEq ι]
    (i : ι) (w : ℝ) (assigned : List (ι × ℝ)) :
    binLoad ((i, w) :: assigned) = addWeight (binLoad assigned) i w := by
  funext j
  by_cases h : j = i <;> simp [binLoad, addWeight, h, eq_comm, add_comm]

lemma sum_addWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (w : ℝ) :
    (∑ j, addWeight x i w j) = (∑ j, x j) + w := by
  calc
    (∑ j, addWeight x i w j) = ∑ j, (x j + if j = i then w else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = i <;> simp [addWeight, h]
    _ = (∑ j, x j) + w := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']

/-- Assigned items retain exactly their total weight. -/
theorem sum_binLoad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (assigned : List (ι × ℝ)) :
    (∑ i, binLoad assigned i) = (assigned.map Prod.snd).sum := by
  induction assigned with
  | nil => simp [binLoad]
  | cons iw rest ih =>
    obtain ⟨i, w⟩ := iw
    rw [binLoad_cons, sum_addWeight, ih]
    simp [add_comm]

/-- Every list of nonnegative weights at most `C` can really be assigned to
bins so that the bin-load spread is at most `C`. -/
theorem exists_balanced_assignment {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (weights : List ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ w ∈ weights, 0 ≤ w ∧ w ≤ C) :
    ∃ assigned : List (ι × ℝ), assigned.map Prod.snd = weights ∧
      ∀ i j, binLoad assigned i ≤ binLoad assigned j + C := by
  induction weights with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro i j
    simpa [binLoad] using hC
  | cons w rest ih =>
    have hw0 : 0 ≤ w := (hw w (by simp)).1
    have hwC : w ≤ C := (hw w (by simp)).2
    have hrest : ∀ v ∈ rest, 0 ≤ v ∧ v ≤ C := by
      intro v hv
      exact hw v (by simp [hv])
    obtain ⟨assigned, hmap, hspread⟩ := ih hrest
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ (binLoad assigned)
      Finset.univ_nonempty
    refine ⟨(i, w) :: assigned, ?_, ?_⟩
    · simp [hmap]
    · rw [binLoad_cons]
      apply add_to_min_preserves_spread (binLoad assigned) i w C hw0 hwC _ hspread
      intro j
      exact hmin j (Finset.mem_univ j)

/-- In that genuine assignment, every bin lies within `C` of the mean. -/
theorem exists_assignment_near_mean {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (weights : List ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ w ∈ weights, 0 ≤ w ∧ w ≤ C) :
    ∃ assigned : List (ι × ℝ), assigned.map Prod.snd = weights ∧
      ∀ i, |binLoad assigned i - weights.sum / (Fintype.card ι : ℝ)| ≤ C := by
  obtain ⟨assigned, hmap, hspread⟩ := exists_balanced_assignment (ι := ι) weights C hC hw
  refine ⟨assigned, hmap, ?_⟩
  have hsum := sum_binLoad assigned
  rw [hmap] at hsum
  intro i
  simpa only [hsum] using spread_bounds_mean (binLoad assigned) C hspread i

#print axioms Erdos821Balance.exists_balanced_assignment
#print axioms Erdos821Balance.exists_assignment_near_mean
#print axioms Erdos821Balance.add_to_min_preserves_spread
#print axioms Erdos821Balance.spread_bounds_mean
end Erdos821Balance
