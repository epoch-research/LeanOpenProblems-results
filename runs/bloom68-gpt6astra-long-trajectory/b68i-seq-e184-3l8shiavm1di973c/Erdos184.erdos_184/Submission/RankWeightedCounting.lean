import Submission.RankWeightedRotation
import Submission.PathCoverCounting

/-!
# Real weighted rotation potential and merge counting

The potential is the actual sum of used-neighbor weights over all endpoints.
We minimize path count and then this real potential in the finite state space.
The first-change closure proves simultaneous strict balance. A legal merge
then makes unused neighborhoods disjoint, for *any* selection of one endpoint
per path. Weighted sums over those finite neighborhoods give the profile.

This module is abstract only in the already established rotation and merge
interfaces. The physical instantiation is in `PhysicalWeightedPathCover`.
No balance or profile inequality is a field of the input cover system.
-/

open scoped BigOperators

namespace PathCoverCounting

variable {T U S : Type*} [DecidableEq T] [DecidableEq U] [Fintype S]

namespace CoverSystem

variable (C : CoverSystem T U S)

/-- Fixed total row mass in the input incidence graph. -/
noncomputable def weightedDegree (w : U → ℝ) (t : T) : ℝ :=
  ∑ v ∈ C.neighbors t, w v

/-- Load into all used input neighbors, not merely the selected attachments. -/
noncomputable def weightedUsedDegree (w : U → ℝ) (s : S) (t : T) : ℝ :=
  (C.attachmentSystem s).weightedUsedDegree w t

noncomputable def weightedUnusedDegree (w : U → ℝ) (s : S) (t : T) : ℝ :=
  ∑ v ∈ C.unusedNeighbors s t, w v

/-- The secondary potential is a finite sum of real endpoint loads. -/
noncomputable def weightedPotential (w : U → ℝ) (s : S) : ℝ :=
  ∑ e ∈ C.endpoints s, C.weightedUsedDegree w s e

lemma weightedUsedDegree_eq_of_used_eq (w : U → ℝ) {s s' : S}
    (h : C.used s' = C.used s) (t : T) :
    C.weightedUsedDegree w s' t = C.weightedUsedDegree w s t := by
  change (∑ v ∈ C.usedNeighbors s' t, w v) = ∑ v ∈ C.usedNeighbors s t, w v
  congr 1
  ext v
  simp only [C.mem_usedNeighbors, h]

/-- Actual used and unused neighborhoods partition the input row. -/
theorem weightedDegree_split (w : U → ℝ) (s : S) (t : T) :
    C.weightedUsedDegree w s t + C.weightedUnusedDegree w s t =
      C.weightedDegree w t := by
  have hsub : C.usedNeighbors s t ⊆ C.neighbors t := by
    intro v hv
    obtain ⟨hv, ha⟩ := C.mem_usedNeighbors.mp hv
    exact C.mem_neighbors.mpr ⟨C.used_subset s hv, ha⟩
  have hdiff : C.neighbors t \ C.usedNeighbors s t = C.unusedNeighbors s t := by
    ext v
    simp only [Finset.mem_sdiff, C.mem_neighbors, C.mem_usedNeighbors,
      C.mem_unusedNeighbors, C.mem_unused]
    tauto
  have h := Finset.sum_sdiff (f := w) hsub
  rw [hdiff] at h
  exact (add_comm _ _).trans h

/-- Real weight conservation, including arbitrary nonnegative weights at
unused rank-zero and rank-one helpers. -/
theorem weight_split (w : U → ℝ) (s : S) :
    (∑ v ∈ C.unused s, w v) + (∑ v ∈ C.used s, w v) = ∑ v ∈ C.helpers, w v :=
  Finset.sum_sdiff (C.used_subset s)

lemma weightedUnusedDegree_nonneg (w : U → ℝ) (hw : ∀ v ∈ C.helpers, 0 ≤ w v)
    (s : S) (t : T) : 0 ≤ C.weightedUnusedDegree w s t := by
  apply Finset.sum_nonneg
  intro v hv
  exact hw v (C.mem_unused.mp (C.mem_unusedNeighbors.mp hv).1).1

/-- Minimum real potential in a fixed-used-set fiber. -/
def WeightedUsedMinimum (w : U → ℝ) (s : S) : Prop :=
  ∀ s', C.used s' = C.used s → C.weightedPotential w s ≤ C.weightedPotential w s'

/-- This is an optimization conclusion, not an input balance certificate. -/
structure WeightedLexMinimum (w : U → ℝ) (s : S) : Prop where
  paths : ∀ s', C.pathCount s ≤ C.pathCount s'
  potential : ∀ s', C.pathCount s' = C.pathCount s →
    C.weightedPotential w s ≤ C.weightedPotential w s'

/-- Real weights cause no well-foundedness issue: both minimizations are over
a nonempty finite state set. No rationality or denominator bound is required. -/
theorem exists_weightedLexMinimum (w : U → ℝ) : ∃ s, C.WeightedLexMinimum w s := by
  classical
  let : Nonempty S := C.nonempty
  obtain ⟨s₀, _, hs₀⟩ := Finset.univ.exists_min_image C.pathCount Finset.univ_nonempty
  let ties := Finset.univ.filter fun s => C.pathCount s = C.pathCount s₀
  have hne : ties.Nonempty := ⟨s₀, by simp [ties]⟩
  obtain ⟨s, hs, hmin⟩ := ties.exists_min_image (C.weightedPotential w) hne
  have heq : C.pathCount s = C.pathCount s₀ := (Finset.mem_filter.mp hs).2
  refine ⟨s, ⟨?_, ?_⟩⟩
  · intro s'
    rw [heq]
    exact hs₀ s' (Finset.mem_univ _)
  · intro s' hp
    exact hmin s' (by simp [ties, hp, heq])

theorem exists_weightedUsedMinimum (w : U → ℝ) (s₀ : S) :
    ∃ s, C.used s = C.used s₀ ∧ C.WeightedUsedMinimum w s := by
  classical
  let fiber := Finset.univ.filter fun s => C.used s = C.used s₀
  obtain ⟨s, hs, hmin⟩ := fiber.exists_min_image (C.weightedPotential w)
    ⟨s₀, by simp [fiber]⟩
  have heq : C.used s = C.used s₀ := (Finset.mem_filter.mp hs).2
  refine ⟨s, heq, ?_⟩
  intro s' hused
  exact hmin s' (by simp [fiber, hused, heq])

lemma WeightedLexMinimum.usedMinimum {w : U → ℝ} {s : S}
    (h : C.WeightedLexMinimum w s) : C.WeightedUsedMinimum w s := by
  intro s' hu
  exact h.potential s' (C.pathCount_eq_of_used_eq hu)

/-- Exact change of the real potential along a reachable endpoint replacement. -/
theorem weightedPotential_replace (w : U → ℝ) {s s' : S} {e z : T}
    (he : e ∈ C.endpoints s) (hu : C.used s' = C.used s)
    (hz : z ∉ (C.endpoints s).erase e)
    (hend : C.endpoints s' = insert z ((C.endpoints s).erase e)) :
    C.weightedPotential w s' + C.weightedUsedDegree w s e =
      C.weightedPotential w s + C.weightedUsedDegree w s z := by
  classical
  have hsum := Finset.sum_erase_add (C.endpoints s) (C.weightedUsedDegree w s) he
  have hnew : C.weightedPotential w s' = C.weightedUsedDegree w s z +
      ∑ t ∈ (C.endpoints s).erase e, C.weightedUsedDegree w s t := by
    simp only [weightedPotential, hend, C.weightedUsedDegree_eq_of_used_eq w hu,
      Finset.sum_insert hz]
  rw [hnew]
  unfold weightedPotential
  linarith

end CoverSystem

namespace Rotations

variable {C : CoverSystem T U S} (R : Rotations C)

include R

/-- A reachable low-load endpoint cannot improve a minimum of the real sum. -/
theorem weightedUsedDegree_le_reachable {w : U → ℝ} {s : S}
    (hmin : C.WeightedUsedMinimum w s) {e : T} (he : e ∈ C.endpoints s)
    {q : S × T} (hq : Relation.ReflTransGen R.step (s, e) q) :
    C.weightedUsedDegree w s e ≤ C.weightedUsedDegree w s q.2 := by
  obtain ⟨hu, _, hend, hz⟩ := R.reachable_invariants he hq
  have hpot := C.weightedPotential_replace w he hu hz hend
  have hle := hmin q.1 hu
  linarith

/-- Simultaneous *strict* rank-weighted endpoint balance, with no global rank
maximum and no minimum row mass. The witness uses finite first-change closure. -/
theorem rank_weighted_endpoint_balance (w : U → ℝ)
    (hw : ∀ v ∈ C.helpers, 0 ≤ w v)
    (hcap : ∀ v ∈ C.helpers, 2 ≤ C.helperDegree v →
      ((C.helperDegree v : ℝ) - 1) * w v ≤ 1)
    {s : S} (hmin : C.WeightedUsedMinimum w s) :
    ∀ e ∈ C.endpoints s, C.weightedUsedDegree w s e < 1 := by
  intro e he
  obtain ⟨q, hq, hlow⟩ := (R.dynamics s e he).exists_reachable_rank_weighted_lt_one
    (C.pairComplete s) w (fun v hv => hw v (C.used_subset s hv))
    (fun v hv => hcap v (C.used_subset s hv))
  exact (R.weightedUsedDegree_le_reachable hmin he (R.forget_fiber_reachable hq)).trans_lt hlow

theorem weightedLexMinimum_endpoint_balance (w : U → ℝ)
    (hw : ∀ v ∈ C.helpers, 0 ≤ w v)
    (hcap : ∀ v ∈ C.helpers, 2 ≤ C.helperDegree v →
      ((C.helperDegree v : ℝ) - 1) * w v ≤ 1)
    {s : S} (hmin : C.WeightedLexMinimum w s) :
    ∀ e ∈ C.endpoints s, C.weightedUsedDegree w s e < 1 :=
  R.rank_weighted_endpoint_balance w hw hcap (hmin.usedMinimum C)

/-- Balance an arbitrary feasible used set without changing the path count. -/
theorem exists_rank_weighted_balanced_same_used (w : U → ℝ)
    (hw : ∀ v ∈ C.helpers, 0 ≤ w v)
    (hcap : ∀ v ∈ C.helpers, 2 ≤ C.helperDegree v →
      ((C.helperDegree v : ℝ) - 1) * w v ≤ 1) (s₀ : S) :
    ∃ s, C.used s = C.used s₀ ∧ C.pathCount s = C.pathCount s₀ ∧
      ∀ e ∈ C.endpoints s, C.weightedUsedDegree w s e < 1 := by
  obtain ⟨s, hu, hmin⟩ := C.exists_weightedUsedMinimum w s₀
  exact ⟨s, hu, C.pathCount_eq_of_used_eq hu,
    R.rank_weighted_endpoint_balance w hw hcap hmin⟩

end Rotations

namespace CoverSystem

variable {C : CoverSystem T U S}

/-- The chosen endpoint can differ from the fixed label of its path. In
particular, it may be whichever actual endpoint has larger row mass. -/
theorem selected_neighbors_pairwiseDisjoint (hmerge : MergeProperty C) {s : S}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s') (select : T → T)
    (hselect : ∀ p ∈ C.representatives s,
      select p ∈ C.endpoints s ∧ C.path s (select p) = p) :
    (C.representatives s : Set T).PairwiseDisjoint (fun p => C.unusedNeighbors s (select p)) := by
  intro p hp q hq hpq
  apply C.disjoint_unusedNeighbors hmerge hmin (hselect p hp).1 (hselect q hq).1
  simpa only [(hselect p hp).2, (hselect q hq).2] using hpq

/-- Weighted merge counting over actual pairwise-disjoint unused neighborhoods. -/
theorem sum_selected_unused_weight_le (hmerge : MergeProperty C) {s : S}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s')
    (w : U → ℝ) (hw : ∀ v ∈ C.helpers, 0 ≤ w v) (select : T → T)
    (hselect : ∀ p ∈ C.representatives s,
      select p ∈ C.endpoints s ∧ C.path s (select p) = p) :
    ∑ p ∈ C.representatives s, C.weightedUnusedDegree w s (select p) ≤
      ∑ v ∈ C.unused s, w v := by
  classical
  unfold weightedUnusedDegree
  rw [← Finset.sum_biUnion (C.selected_neighbors_pairwiseDisjoint hmerge hmin select hselect)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.biUnion_subset.mpr
    intro p _ v hv
    exact (C.mem_unusedNeighbors.mp hv).1
  · intro v hv _
    exact hw v (C.mem_unused.mp hv).1

/-- Any endpoint score below its input row mass has positive-part excess
bounded by the mass of its unused neighborhood. -/
theorem endpoint_excess_le_unused {s : S} (w : U → ℝ)
    (hw : ∀ v ∈ C.helpers, 0 ≤ w v) {e : T}
    (hbalance : C.weightedUsedDegree w s e < 1) {a : ℝ}
    (ha : a ≤ C.weightedDegree w e) :
    max 0 (a - 1) ≤ C.weightedUnusedDegree w s e := by
  apply max_le (C.weightedUnusedDegree_nonneg w hw s e)
  have hsplit := C.weightedDegree_split w s e
  linarith

/-- Deterministic positive-part profile. `score` may be the current row mass,
or a filtered lower envelope of the original row mass. There is no profile
premise: the conclusion is obtained by summing the disjoint unused supply. -/
theorem selected_profile_bound (hmerge : MergeProperty C) {s : S}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s')
    (w : U → ℝ) (hw : ∀ v ∈ C.helpers, 0 ≤ w v)
    (hbalance : ∀ e ∈ C.endpoints s, C.weightedUsedDegree w s e < 1)
    (score : T → ℝ) (hscore : ∀ e ∈ C.endpoints s, score e ≤ C.weightedDegree w e)
    (select : T → T) (hselect : ∀ p ∈ C.representatives s,
      select p ∈ C.endpoints s ∧ C.path s (select p) = p) :
    (∑ p ∈ C.representatives s, max 0 (score (select p) - 1)) +
      (∑ v ∈ C.used s, w v) ≤ ∑ v ∈ C.helpers, w v := by
  have hlocal : (∑ p ∈ C.representatives s, max 0 (score (select p) - 1)) ≤
      ∑ p ∈ C.representatives s, C.weightedUnusedDegree w s (select p) := by
    apply Finset.sum_le_sum
    intro p hp
    exact C.endpoint_excess_le_unused w hw (hbalance _ (hselect p hp).1)
      (hscore _ (hselect p hp).1)
  have hcount := C.sum_selected_unused_weight_le hmerge hmin w hw select hselect
  have hsplit := C.weight_split w s
  linarith

/-- The untruncated selected-endpoint sum is strictly below unused mass if
there is at least one path. This strict statement is not asserted at `p = 0`. -/
theorem selected_excess_lt_unused (hmerge : MergeProperty C) {s : S}
    (hmin : ∀ s', C.pathCount s ≤ C.pathCount s')
    (w : U → ℝ) (hw : ∀ v ∈ C.helpers, 0 ≤ w v)
    (hbalance : ∀ e ∈ C.endpoints s, C.weightedUsedDegree w s e < 1)
    (select : T → T) (hselect : ∀ p ∈ C.representatives s,
      select p ∈ C.endpoints s ∧ C.path s (select p) = p)
    (hne : (C.representatives s).Nonempty) :
    (∑ p ∈ C.representatives s, (C.weightedDegree w (select p) - 1)) <
      ∑ v ∈ C.unused s, w v := by
  apply lt_of_lt_of_le _ (C.sum_selected_unused_weight_le hmerge hmin w hw select hselect)
  apply Finset.sum_lt_sum_of_nonempty hne
  intro p hp
  have hb := hbalance _ (hselect p hp).1
  have hs := C.weightedDegree_split w s (select p)
  linarith

end CoverSystem

end PathCoverCounting
