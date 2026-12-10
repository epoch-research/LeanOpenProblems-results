import Submission.StarWindowBridgeScheduleTariffs

/-! # Explicit current-graph controls at every positive adaptive history -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridgeSchedule
open SimpleGraph StarWindow StarWindowRouting StarWindowInduced StarWindowBridge
open StarWindowPuncture StarWindowFiniteKernel
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]
variable {U T : Finset V} {rdeg : V → ℝ} {N d g : ℝ} {cap n : ℕ}
variable (B : BulkData H U T rdeg N d g cap) (S : Slots T n) (hn : n ≤ cap)

/-- A supported live past uses precisely the NEW actual-survivor alphabet law. -/
theorem kernel_at_supported {j : ℕ} (hj : j < n) (h : History (PathAlphabet H) j)
    (hh : 0 < (historyLaw (kernel B S hn) j).weight h) :
    let hs := (supported B S hn j hj.le h hh).small
    kernel B S hn j h =
      (request B S h (hj.le.trans hn) hs ⟨j,hj⟩).alphabetLaw (mixing B h (hj.le.trans hn) hs) := by
  dsimp only
  rw [kernel, dif_pos hj, dif_pos (supported B S hn j hj.le h hh).small]

/-- Full physical taboo, current minimum d/16, current gap g/32768, and EACH
terminal's own reference-degree access /16 are derived, not assumed. -/
theorem current_controls {j : ℕ} (hj : j < n) (h : History (PathAlphabet H) j)
    (hh : 0 < (historyLaw (kernel B S hn) j).weight h) :
    let hs := (supported B S hn j hj.le h hh).small
    let W := taboo (U := U) h
    let req := request B S h (hj.le.trans hn) hs ⟨j,hj⟩
    W.card ≤ j * (ell N g d + 1) ∧
      HasGap (survivorGraph (graph H U) W) (g / 32768) ∧
      (∀ v, d / 16 ≤ ((survivorGraph (graph H U) W).degree v : ℝ)) ∧
      rdeg (S.left ⟨j,hj⟩) / 16 ≤ (req.leftAccess.card : ℝ) ∧
      rdeg (S.right ⟨j,hj⟩) / 16 ≤ (req.rightAccess.card : ℝ) := by
  dsimp only
  let hs := (supported B S hn j hj.le h hh).small
  exact ⟨taboo_card h hs, (mixing B h (hj.le.trans hn) hs).gap,
    (mixing B h (hj.le.trans hn) hs).min_le,
    request_left B S h (hj.le.trans hn) hs ⟨j,hj⟩,
    request_right B S h (hj.le.trans hn) hs ⟨j,hj⟩⟩

/-- The once-fixed architecture time is unchanged even after the realized deletion. -/
theorem fixed_time {j : ℕ} (hj : j < n) (h : History (PathAlphabet H) j)
    (hh : 0 < (historyLaw (kernel B S hn) j).weight h) :
    (mixing B h (hj.le.trans hn) (supported B S hn j hj.le h hh).small).t =
      StarWindowMixing.windowTime N g d := rfl
end StarWindowBridgeSchedule
