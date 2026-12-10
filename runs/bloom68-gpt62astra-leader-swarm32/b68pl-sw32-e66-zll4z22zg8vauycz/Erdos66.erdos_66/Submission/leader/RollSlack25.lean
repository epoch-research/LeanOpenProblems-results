import Submission.Control
import Submission.RollCore
import Submission.RollBounds20

/-! # Arbitrary width-dependent macrocell slack in adjacent epochs

The schedule's mesh bound is evaluated at the previous epoch. The clock predicate can
be tested at the actual log lower radix of that epoch, so no explicit inverse power
of the window width is needed. -/

namespace Erdos66.Roll.Slack25
open Filter Finset Schedule20
variable {M : Model}

/-- The last clock variable is a logarithmic length, bounded below in applications. -/
def stageGood (y : ℕ → ℝ) : Test := fun d _ x => 0 < y d ∧ -(4/3) * Real.log (y d) ≤ x

theorem stageGood_admissible {y : ℕ → ℝ} (hy : ∀ᶠ d in atTop, 0 < y d) :
    (stageGood y).admissible := by
  filter_upwards [hy] with d hd
  exact .of_forall fun _ => (eventually_ge_atTop _).mono (fun _ h ↦ ⟨hd,h⟩)

/-- The period used for any centered pair of charts in true epoch `v` is small
compared to the start of the preceding epoch, by *any* prescribed width tolerance. -/
theorem eventual_macro_slack (H : Rates M) {D J : ℕ → ℕ} {y : ℕ → ℝ}
    (hD : width M =ᶠ[atTop] D) (hmeet : M.meets D J (stageGood y)) :
    ∀ᶠ v in atTop, (M.U v:ℝ) / (M.N (v-1):ℝ) ≤ y (D v) := by
  have hu : ∀ᶠ v in atTop, Real.log (M.U (v-6*D v-10)) ≤ Real.log (M.L (v-1)) := by
    filter_upwards [hD, eventually_ge_atTop 1] with v hv h1
    apply Real.log_le_log (by exact_mod_cast M.U_pos _)
    apply Nat.cast_le.mpr
    apply M.U_mono
    have hleft := H.left_step (v-1)
    rw [Nat.sub_add_cancel h1] at hleft
    have := M.left_le v
    change v - M.left v = D v at hv
    omega
  have hprev : ∀ᶠ v in atTop,
      ell M v - ell M (v-1) ≤ Real.log (M.L (v-1))/4 := by
    obtain ⟨v0,hv0⟩ := eventually_atTop.mp (ell_succ_small_logL H)
    refine eventually_atTop.mpr ⟨v0+1,fun v hv ↦ ?_⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ v)] using hv0 (v-1) (by omega)
  filter_upwards [Model.meets_self hmeet _ hu, hprev] with v hy hmesh
  have hpU : (0:ℝ) < M.U v := by exact_mod_cast M.U_pos _
  have hpN : (0:ℝ) < M.N (v-1) := by exact_mod_cast M.N_pos _
  apply (Real.log_le_log_iff (div_pos hpU hpN) hy.1).mp
  rw [Real.log_div hpU.ne' hpN.ne']
  have hL : Real.log (M.L (v-1):ℝ) ≤ Real.log (M.L v:ℝ) :=
    Real.log_le_log (by exact_mod_cast M.L_pos _) (by exact_mod_cast M.U_mono (H.mono (Nat.sub_le v 1)))
  have he : ell M v = Real.log (M.U v:ℝ) + Real.log (M.L v:ℝ) := ell_eq H _
  change ell M v - Real.log (M.N (v-1):ℝ) ≤ Real.log (M.L (v-1):ℝ)/4 at hmesh
  have htol := hy.2
  change -(4/3)*Real.log (y (D v)) ≤ Real.log (M.L (v-1):ℝ) at htol
  linarith

/-- One-sided as the lower bound on `n` is unnecessary. -/
theorem eventual_log_bound (H : Rates M) :
    ∀ᶠ v in atTop, ∀ n < M.N (v+1), Real.log (n+1:ℝ) ≤ 2*Real.log (M.N v:ℝ) := by
  filter_upwards [ell_succ_small_logL H] with v hv n hn
  have hlog : Real.log (n+1:ℝ) ≤ ell M (v+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have he : ell M v = Real.log (M.U v:ℝ) + Real.log (M.L v:ℝ) := ell_eq H _
  have hU := Real.log_nonneg (by exact_mod_cast M.U_pos v : (1:ℝ) ≤ M.U v)
  have hL := Real.log_nonneg (by exact_mod_cast M.L_pos v : (1:ℝ) ≤ M.L v)
  change Real.log (n+1:ℝ) ≤ 2*ell M v
  linarith

end Erdos66.Roll.Slack25
