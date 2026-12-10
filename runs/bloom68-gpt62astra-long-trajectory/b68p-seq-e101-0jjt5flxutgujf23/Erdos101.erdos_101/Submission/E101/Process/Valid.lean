import Submission.E101.Process.ValidPatch
import Submission.E101.Process.EncodeValid
import Submission.E101.Process.OrbitLimitCompact
import Submission.E101.Process.OrbitLimitWindow

/-! # Validity and patch lifts on the finite-source hull

`valid_patchLiftable_of_mem_orbitTailClosure` is pointwise, for arbitrary
sampling windows and any tail index `N`. It requires neither a law nor a limit
subsequence. In particular if a selected component has support in the `N`th
hull, apply the theorem to that support inclusion, not to a hypothetical weak
limit representation of the component.

For a live `P : Finset Cell` and `0 < ε`, eliminate `PatchLiftable x` with
`obtain ⟨L⟩ := hlift P hP ε hε`. Use `L.D`, `L.used`, `L.same_iff`,
`L.pos_lt`, `L.vel_lt`, `L.off_lt` and `L.D.cap`. Only the lifts have an
exact global cap; no passage of that cap to an exact infinite drawing is used.
-/

namespace E101.Process
open Topology MeasureTheory

/-- The finite encoder satisfies precisely the weak version of the shield
used in the closed validity law, in every rerooted lab. -/
theorem root_valid {gap c B : ℝ} (S : Restart.Sample gap c B) (g : Cell) : Valid gap (rootCode S g) where
  refl_iff := root_same_refl_iff S g
  symm := root_same_symm S g
  trans := root_same_trans S g
  same_data := root_same_data S g
  same_at_live := root_same_at_live S g
  cross_vel := root_cross_vel S g
  separated := root_separated S g
  nonwitness hp hi other := (root_nonwitness S g hp hi other).le

/-- Keep the one exact joint drawing for `y`; charge only the finite
coordinate errors to the target `x`. In particular no names are identified
in this operation, even for slots at different sites. -/
def ExactPatchLift.approxOfNear {x y : Code} {P : Finset Cell} {ε : ℝ}
    (L : ExactPatchLift y P) (h : PatchNear x y P ε) : ApproxPatchLift x P ε where
  W := L.W
  D := L.D
  used := L.used
  pos_lt p := by rw [L.pos_eq]; exact h.pos_lt p
  vel_lt p k := by rw [L.vel_eq]; exact h.vel_lt p k
  off_lt p k := by rw [L.off_eq]; exact h.off_lt p k
  same_iff p q k l := h.same_eq p q k l ▸ L.same_iff p q k l

variable {gap c B : ℝ} {S : ℕ → Restart.Sample gap c B} {W : ℕ → Finset Cell} {N : ℕ} {x : Code}

/-- Closed validity passes from the actually sampled translates to the entire tail hull. -/
theorem valid_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N) : Valid gap x := by
  apply closure_minimal (t := {z | Valid gap z}) _ (isClosed_valid gap) hx
  rintro _ ⟨n, _, g, _, rfl⟩
  exact root_valid (S n) g

/-- One root in one sample from this tail passes *all* the metric and name
tests on `P`. This stronger source statement also tests bits on empty cells
if the caller includes them in the window. -/
theorem exists_rootCode_patchNear_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N)
    (P : Finset Cell) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, ∃ g ∈ W n, PatchNear x (rootCode (S n) g) P ε := by
  obtain ⟨_, h, n, hn, g, hg, rfl⟩ :=
    mem_closure_iff_nhds.mp hx {y | PatchNear x y P ε} (eventually_patchNear x P hε)
  exact ⟨n, hn, g, hg, h⟩

/-- Approximate any live finite patch at any positive tolerance by an actual
capped diagram, simultaneously for **all** its sites, slots, and pairs. -/
theorem patchLiftable_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N) : PatchLiftable x := by
  intro P hP ε hε
  obtain ⟨n, _, g, _, h⟩ := exists_rootCode_patchNear_of_mem_orbitTailClosure hx P hε
  exact ⟨(root_patchLift (S n) g P (h.live_of_live hP)).approxOfNear h⟩

/-- Pointwise endpoint, also for the support inclusions furnished by ergodic selection. -/
theorem valid_patchLiftable_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N) : Valid gap x ∧ PatchLiftable x :=
  ⟨valid_of_mem_orbitTailClosure hx, patchLiftable_of_mem_orbitTailClosure hx⟩

namespace IsOrbitLimit
variable {hW : ∀ n, (W n).Nonempty} {s : ℕ → ℕ} {μ : ProbabilityMeasure Code}
  (h : IsOrbitLimit Code.shift W hW (fun n ↦ encode (S n)) s μ)
include h

theorem valid_patchLiftable_of_mem_support (hx : x ∈ (μ : Measure Code).support) :
    Valid gap x ∧ PatchLiftable x :=
  valid_patchLiftable_of_mem_orbitTailClosure (h.support_subset_orbitTailClosure 0 hx)

theorem ae_valid_patchLiftable : ∀ᵐ x ∂(μ : Measure Code), Valid gap x ∧ PatchLiftable x :=
  (h.ae_mem_orbitTailClosure 0).mono fun _ hx ↦ valid_patchLiftable_of_mem_orbitTailClosure hx

end IsOrbitLimit
end E101.Process
