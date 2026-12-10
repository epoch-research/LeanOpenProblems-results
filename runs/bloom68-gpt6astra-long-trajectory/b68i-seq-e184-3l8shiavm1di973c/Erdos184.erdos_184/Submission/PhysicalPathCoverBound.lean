import Submission.PhysicalPathOperations
import Submission.PhysicalPathGeometry

/-!
# The physical distinct-helper open-path-cover bound

This instantiates `exists_pathCover_bound` using only a finite mandatory
matching and terminal-helper incidence. The resulting state is an actual
acyclic graph on the disjoint vertex type `Sum T U`; all its nontrivial
components are open paths and every mandatory matching edge is retained.
No rotation, merge, endpoint-pairing, or numerical resource premise remains.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- Distinct available helper neighbors in the input incidence graph. -/
noncomputable def terminalDegree (B : T → U → Prop) (t : T) : ℕ :=
  (Finset.univ.filter (B t)).card

/-- Distinct terminal neighbors of a physical helper in the input graph. -/
noncomputable def helperDegree (B : T → U → Prop) (v : U) : ℕ :=
  (Finset.univ.filter fun t => B t v).card

namespace State

variable {M : Matching T} {B : T → U → Prop}

noncomputable def pathCount (s : State M B) : ℕ := s.representatives.card

/-- Used-helper degree counts input neighbors, not just the selected spokes. -/
noncomputable def usedDegree (s : State M B) (t : T) : ℕ :=
  (s.used.filter (B t)).card

/-- The exact real resource balance for the physical unused-helper supply. -/
theorem unused_card_real (s : State M B) :
    ((Finset.univ \ s.used).card : ℝ) =
      (Fintype.card U : ℝ) - (Fintype.card T / 2 : ℕ) + s.pathCount := by
  simpa [PathCoverCounting.CoverSystem.pathCount, PathCoverCounting.CoverSystem.unused,
    coverSystem, pathCount] using
    (coverSystem M B).unused_card_real s

end State

/-- The full unweighted HP conclusion for actual physical open forests.
Only the fixed mandatory matching, incidence relation, and incidence degree
bounds are inputs. The empty-terminal case is included. -/
theorem exists_open_pathCover_bound (M : Matching T) (B : T → U → Prop)
    {r : ℕ} (hupper : ∀ v, helperDegree B v ≤ r)
    {a : ℝ} (hlower : ∀ t, a ≤ (terminalDegree B t : ℝ))
    (hpositive : 0 < a - max 0 ((r : ℝ) - 2)) :
    ∃ s : State M B,
      (∀ e ∈ s.endpoints, s.usedDegree e ≤ r - 2) ∧
      (s.pathCount : ℝ) * (a - max 0 ((r : ℝ) - 2)) ≤
        (Fintype.card U : ℝ) - (Fintype.card T / 2 : ℕ) + s.pathCount ∧
      (s.pathCount : ℝ) ≤ (Fintype.card U : ℝ) / (a - max 0 ((r : ℝ) - 2)) := by
  have hu : ∀ v ∈ (coverSystem M B).helpers,
      (coverSystem M B).helperDegree v ≤ r := fun v _ => hupper v
  have hl : ∀ t ∈ (coverSystem M B).terminals,
      a ≤ ((coverSystem M B).degree t : ℝ) := fun t _ => hlower t
  obtain ⟨s, _, hb, hc, hd⟩ := (coverSystem M B).exists_pathCover_bound
    (rotations M B) (mergeProperty M B) hu hl hpositive
  exact ⟨s, hb, by simpa [PathCoverCounting.CoverSystem.pathCount, coverSystem,
    State.pathCount] using hc, by simpa [PathCoverCounting.CoverSystem.pathCount,
    coverSystem, State.pathCount] using hd⟩

/-- The stronger count equals the number of unused physical helpers, not a
truncated subtraction of natural numbers. -/
theorem exists_open_pathCover_unused_bound (M : Matching T) (B : T → U → Prop)
    {r : ℕ} (hupper : ∀ v, helperDegree B v ≤ r)
    {a : ℝ} (hlower : ∀ t, a ≤ (terminalDegree B t : ℝ))
    (hpositive : 0 < a - max 0 ((r : ℝ) - 2)) :
    ∃ s : State M B,
      (∀ e ∈ s.endpoints, s.usedDegree e ≤ r - 2) ∧
      (s.pathCount : ℝ) * (a - max 0 ((r : ℝ) - 2)) ≤ (Finset.univ \ s.used).card ∧
      (s.pathCount : ℝ) ≤ (Fintype.card U : ℝ) / (a - max 0 ((r : ℝ) - 2)) := by
  obtain ⟨s, hb, hc, hd⟩ := exists_open_pathCover_bound M B hupper hlower hpositive
  exact ⟨s, hb, by rwa [s.unused_card_real], hd⟩

/-- Integer floor form of the same physical theorem. -/
theorem exists_open_pathCover_nat_bound (M : Matching T) (B : T → U → Prop)
    {r a : ℕ} (hupper : ∀ v, helperDegree B v ≤ r)
    (hlower : ∀ t, a ≤ terminalDegree B t) (hpositive : 0 < a - (r - 2)) :
    ∃ s : State M B, (∀ e ∈ s.endpoints, s.usedDegree e ≤ r - 2) ∧
      s.pathCount ≤ Fintype.card U / (a - (r - 2)) := by
  obtain ⟨s, hs⟩ := (coverSystem M B).exists_lexMinimum
  have hu : ∀ v ∈ (coverSystem M B).helpers,
      (coverSystem M B).helperDegree v ≤ r := fun v _ => hupper v
  have hl : ∀ t ∈ (coverSystem M B).terminals,
      a ≤ (coverSystem M B).degree t := fun t _ => hlower t
  exact ⟨s, (rotations M B).lexMinimum_endpoint_balance hu hs,
    by simpa [PathCoverCounting.CoverSystem.pathCount, coverSystem, State.pathCount]
      using hs.nat_div_bound (rotations M B) (mergeProperty M B) hu hl hpositive⟩

end PhysicalPathCover
