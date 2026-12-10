import Submission.RankWeightedCounting
import Submission.PhysicalCompositeCover

/-!
# Deterministic rank-weighted HP on actual physical components

Input: a mandatory matching `M`, any incidence relation `B`, and nonnegative
helper weights with `(helperDegree B v - 1) * w v ≤ 1` at ranks at least two.
There is an actual acyclic matching-and-distinct-helper state whose every
exposed endpoint has used-neighbor mass strictly below one, and whose sum of
positive-part maximum endpoint masses plus used-helper weight is at most the
total helper weight. The state also minimizes the actual number of paths.

The component endpoints and walks are the already proved physical ones from
`PhysicalCompositeCover`. No path data, endpoint balance, or packing profile
is postulated. This is a deterministic open-forest result, not a probability
law, cycle-closing theorem, or target-conjecture claim.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- The fixed input row mass `L(t)`, including unused neighbors of any rank. -/
noncomputable def rowMass (B : T → U → Prop) (w : U → ℝ) (t : T) : ℝ :=
  ∑ v ∈ Finset.univ.filter (B t), w v

/-- Total helper supply `Q`. -/
noncomputable def totalWeight (w : U → ℝ) : ℝ := ∑ v, w v

/-- Only helpers of actual available incidence rank at least two are bounded.
Nonnegativity is a separate input. Rank-zero/one weights can be arbitrarily large. -/
def RankFeasible (B : T → U → Prop) (w : U → ℝ) : Prop :=
  ∀ v, 2 ≤ helperDegree B v → ((helperDegree B v : ℝ) - 1) * w v ≤ 1

namespace State

variable {M : Matching T} {B : T → U → Prop}

/-- Input-neighbor weight into USED helpers, not selected-spoke weight. -/
noncomputable def usedMass (s : State M B) (w : U → ℝ) (t : T) : ℝ :=
  ∑ v ∈ s.used.filter (B t), w v

noncomputable def usedWeight (s : State M B) (w : U → ℝ) : ℝ :=
  ∑ v ∈ s.used, w v

noncomputable def unusedNeighbors (s : State M B) (t : T) : Finset U :=
  (Finset.univ \ s.used).filter (B t)

/-- Sum over exactly one index for each actual terminal-containing component.
`componentLeft` and `componentRight` are the distinct endpoints of its genuine
simple `componentWalk`, whose support and edges equal that physical component. -/
noncomputable def endpointProfile (s : State M B) (L : T → ℝ) : ℝ :=
  ∑ p ∈ s.representatives,
    max 0 (max (L (s.componentLeft p)) (L (s.componentRight p)) - 1)

lemma endpointProfile_nonneg (s : State M B) (L : T → ℝ) :
    0 ≤ s.endpointProfile L :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

/-- The larger-score endpoint is selected from the actual component leaves. -/
noncomputable def maxEndpoint (s : State M B) (L : T → ℝ) (p : T) : T :=
  if L (s.componentLeft p) ≤ L (s.componentRight p) then s.componentRight p
    else s.componentLeft p

lemma maxEndpoint_value (s : State M B) (L : T → ℝ) (p : T) :
    L (s.maxEndpoint L p) = max (L (s.componentLeft p)) (L (s.componentRight p)) := by
  by_cases h : L (s.componentLeft p) ≤ L (s.componentRight p)
  · simp [maxEndpoint, h]
  · simp [maxEndpoint, h, max_eq_left (le_of_not_ge h)]

lemma maxEndpoint_mem_endsOf (s : State M B) (L : T → ℝ) (p : T) :
    s.maxEndpoint L p ∈ s.endsOf p := by
  rw [s.component_endsOf]
  unfold maxEndpoint
  split <;> simp

lemma maxEndpoint_endpoint (s : State M B) (L : T → ℝ) (p : T) :
    s.maxEndpoint L p ∈ s.endpoints :=
  ((s.mem_endsOf _ _).mp (s.maxEndpoint_mem_endsOf L p)).1

lemma maxEndpoint_path (s : State M B) (L : T → ℝ) {p : T}
    (hp : p ∈ s.representatives) : s.path (s.maxEndpoint L p) = p := by
  have hr := ((s.mem_endsOf _ _).mp (s.maxEndpoint_mem_endsOf L p)).2
  have h := s.path_eq_of_reachable hr
  rw [s.path_representative hp] at h
  exact h.symm

/-- Rank at least two for every USED helper is derived from actual attachments. -/
theorem used_helper_rank (s : State M B) {v : U} (hv : v ∈ s.used) :
    2 ≤ helperDegree B v :=
  RotationClosure.AttachmentSystem.helperDegree_ge_two
    ((coverSystem M B).pairComplete s) hv

theorem not_used_of_rank_lt_two (s : State M B) {v : U}
    (hv : helperDegree B v < 2) : v ∉ s.used :=
  fun h => (not_le_of_gt hv) (s.used_helper_rank h)

/-- Distinct actual paths cannot share an unused helper at a path-count
minimum: the existing physical merge would strictly lower the count. -/
theorem minimal_disjoint_unusedNeighbors (s : State M B)
    (hmin : ∀ s' : State M B, s.pathCount ≤ s'.pathCount)
    {e f : T} (he : e ∈ s.endpoints) (hf : f ∈ s.endpoints)
    (hsep : ¬s.graph.Reachable (.inl e) (.inl f)) :
    Disjoint (s.unusedNeighbors e) (s.unusedNeighbors f) := by
  apply (coverSystem M B).disjoint_unusedNeighbors (mergeProperty M B) hmin he hf
  exact fun h => hsep ((s.path_eq_iff_reachable e f).mp h)

/-- A feasible physical used set can always be rebalanced by the weighted
rotation potential without changing it or the number of components. -/
theorem exists_rank_weighted_balanced_same_used (s₀ : State M B) (w : U → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hcap : RankFeasible B w) :
    ∃ s : State M B, s.used = s₀.used ∧ s.pathCount = s₀.pathCount ∧
      ∀ e ∈ s.endpoints, s.usedMass w e < 1 := by
  obtain ⟨s, hu, hp, hb⟩ := (rotations M B).exists_rank_weighted_balanced_same_used w
    (fun v _ => hw v) (fun v _ => hcap v) s₀
  exact ⟨s, hu, hp, hb⟩

/-- Empty terminal sets contribute no path and no used weight, even with
nonempty helper supply and arbitrarily large rank-zero weights. -/
theorem empty_weighted_profile [IsEmpty T] (s : State M B) (w : U → ℝ) (L : T → ℝ) :
    s.endpointProfile L = 0 ∧ s.usedWeight w = 0 := by
  obtain ⟨hu, _, hp⟩ := s.empty_terminals
  simp [endpointProfile, usedWeight, hu, hp]

end State

/-- The score version also supports deterministic incidence filtering: any
fixed terminal score dominated by the available row mass can be used in the
profile, while balance is measured against the available incidence itself. -/
theorem exists_rank_weighted_score_pathCover (M : Matching T) (B : T → U → Prop)
    (w : U → ℝ) (hw : ∀ v, 0 ≤ w v) (hcap : RankFeasible B w)
    (L : T → ℝ) (hL : ∀ t, L t ≤ rowMass B w t) :
    ∃ s : State M B,
      (∀ s' : State M B, s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ s.endpoints, s.usedMass w e < 1) ∧
      (∀ e ∈ s.endpoints, ∀ f ∈ s.endpoints,
        ¬s.graph.Reachable (.inl e) (.inl f) →
        Disjoint (s.unusedNeighbors e) (s.unusedNeighbors f)) ∧
      s.endpointProfile L + s.usedWeight w ≤ totalWeight w := by
  let C := coverSystem M B
  obtain ⟨s, hs⟩ := C.exists_weightedLexMinimum w
  have hw' : ∀ v ∈ C.helpers, 0 ≤ w v := fun v _ => hw v
  have hcap' : ∀ v ∈ C.helpers, 2 ≤ C.helperDegree v →
      ((C.helperDegree v : ℝ) - 1) * w v ≤ 1 := fun v _ => hcap v
  have hb := (rotations M B).weightedLexMinimum_endpoint_balance w hw' hcap' hs
  have hmin : ∀ s' : State M B, s.pathCount ≤ s'.pathCount := hs.paths
  refine ⟨s, hmin, hb, fun e he f hf hsep =>
    s.minimal_disjoint_unusedNeighbors hmin he hf hsep, ?_⟩
  have hselect : ∀ p ∈ C.representatives s,
      s.maxEndpoint L p ∈ C.endpoints s ∧ C.path s (s.maxEndpoint L p) = p :=
    fun p hp => ⟨s.maxEndpoint_endpoint L p, s.maxEndpoint_path L hp⟩
  have hc := C.selected_profile_bound (mergeProperty M B) hs.paths w hw' hb L
    (fun t _ => hL t) (s.maxEndpoint L) hselect
  change (∑ p ∈ s.representatives, max 0 (L (s.maxEndpoint L p) - 1)) +
    s.usedWeight w ≤ totalWeight w at hc
  simpa only [s.maxEndpoint_value, State.endpointProfile] using hc

/-- **Deterministic rank-weighted HP (BS Theorem 6.1).** All paths and endpoints
are actual physical components. Only matching, incidence, nonnegative helper
weights, and their individual rank bounds are inputs. In particular no row
minimum, uniform maximum rank, or degree-ratio assumption is required. -/
theorem exists_rank_weighted_pathCover (M : Matching T) (B : T → U → Prop)
    (w : U → ℝ) (hw : ∀ v, 0 ≤ w v) (hcap : RankFeasible B w) :
    ∃ s : State M B,
      (∀ s' : State M B, s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ s.endpoints, s.usedMass w e < 1) ∧
      (∀ e ∈ s.endpoints, ∀ f ∈ s.endpoints,
        ¬s.graph.Reachable (.inl e) (.inl f) →
        Disjoint (s.unusedNeighbors e) (s.unusedNeighbors f)) ∧
      s.endpointProfile (rowMass B w) + s.usedWeight w ≤ totalWeight w :=
  exists_rank_weighted_score_pathCover M B w hw hcap (rowMass B w) (fun _ => le_rfl)

/-- Literal-sum form of the requested interface, using the existing physical
component endpoint API and no auxiliary certificate structure. -/
theorem exists_rank_weighted_profile (M : Matching T) (B : T → U → Prop)
    (w : U → ℝ) (hw : ∀ v, 0 ≤ w v) (hcap : RankFeasible B w) :
    ∃ s : State M B,
      (∀ e ∈ s.endpoints, (∑ v ∈ s.used.filter (B e), w v) < 1) ∧
      (∑ p ∈ s.representatives,
        max 0 (max (rowMass B w (s.componentLeft p))
          (rowMass B w (s.componentRight p)) - 1)) + (∑ v ∈ s.used, w v) ≤ ∑ v, w v := by
  obtain ⟨s, _, hb, _, hp⟩ := exists_rank_weighted_pathCover M B w hw hcap
  exact ⟨s, hb, hp⟩

/-- The strict untruncated inequality for any choice of one actual endpoint
per component. Nonempty paths are essential for this version of strictness. -/
theorem State.selected_excess_lt_unused {M : Matching T} {B : T → U → Prop}
    (s : State M B) (w : U → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hmin : ∀ s' : State M B, s.pathCount ≤ s'.pathCount)
    (hb : ∀ e ∈ s.endpoints, s.usedMass w e < 1)
    (select : T → T) (hselect : ∀ p ∈ s.representatives,
      select p ∈ s.endpoints ∧ s.path (select p) = p)
    (hne : s.representatives.Nonempty) :
    (∑ p ∈ s.representatives, (rowMass B w (select p) - 1)) <
      totalWeight w - s.usedWeight w := by
  have h := (coverSystem M B).selected_excess_lt_unused (mergeProperty M B) hmin
    w (fun v _ => hw v) hb select hselect hne
  have hs := (coverSystem M B).weight_split w s
  change (∑ v ∈ Finset.univ \ s.used, w v) + s.usedWeight w = totalWeight w at hs
  change (∑ p ∈ s.representatives, (rowMass B w (select p) - 1)) <
    ∑ v ∈ Finset.univ \ s.used, w v at h
  linarith

end PhysicalPathCover
