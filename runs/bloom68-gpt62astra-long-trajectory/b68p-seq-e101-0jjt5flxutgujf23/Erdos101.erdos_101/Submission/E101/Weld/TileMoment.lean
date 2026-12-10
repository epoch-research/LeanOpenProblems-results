import Submission.E101.Weld.TileTrim
import Submission.E101.Stationary.CrossLocal

/-! # Paying a bad tile with the available first moment

For the *two separated ports only*, `CrossMean` already supplies the L¹
large-tile limit of the unmarked crossing density from strip first moments.
This is the cost used on bad tiles; the square of a strip count is not used.
-/
namespace E101.Weld
open MeasureTheory Filter Set ProbabilityTheory Stationary
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform in the failure event, even one testing an adaptive chart. -/
theorem bad_mass_le {J : Ω → ℝ} (hJ : Integrable J μ) (rate : ℝ) (bad : Set Ω) :
    ∫ x in bad, 1 + J x ∂μ ≤ (1+rate)*μ.real bad + ∫ x, |J x-rate| ∂μ := by
  have hi := (hJ.sub (integrable_const rate)).abs
  calc _ ≤ ∫ x in bad, (1+rate) + |J x-rate| ∂μ := by
          apply integral_mono ((integrable_const _).add hJ.integrableOn) ((integrable_const _).add hi.integrableOn)
          intro x; change 1 + J x ≤ (1+rate) + |J x - rate|; linarith only [le_abs_self (J x-rate)]
       _ = _ := integral_add (integrable_const _) hi.integrableOn
       _ ≤ _ := by
          rw [setIntegral_const,smul_eq_mul,mul_comm (μ.real bad)]
          exact add_le_add le_rfl (setIntegral_le_integral hi (ae_of_all _ (fun _ => abs_nonneg _)))

/-- A concrete producer bound at fixed tile side. First make the L¹ error
small at large `s`, then trim the finite menu to make the remaining bad
event small at that same side. No independence conditions. -/
theorem eventually_bad_crossing_bill {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω]
    {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)} {v : A → ℝ} {w : B → ℝ}
    (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ bad : Set Ω,
      ∫ x in bad, 1 + ((n:ℝ)*n)⁻¹ * (crossing v w (ν x) (κ x)).real (crossSquare n ×ˢ univ) ∂μ ≤
        (1 + (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real univ)*μ.real bad + ε := by
  filter_upwards [(K.tendsto_crossCount L sep erg MeasurableSet.univ).eventually_le_const hε] with n hn bad
  have hi := K.integrable_local_crossings L sep erg ((measurableSet_crossSquare (n:ℝ)).prod (MeasurableSet.univ (α := A × B)))
    (D := 2*(n:ℝ)) (fun p hp => by
      obtain ⟨⟨⟨a,b⟩,c,d⟩,_⟩ := hp
      rw [abs_of_nonneg a,abs_of_nonneg c]; linarith)
  exact (bad_mass_le (hi.const_mul _) ((crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real univ) bad).trans (add_le_add le_rfl hn)

/-- Markov on the *one halo sum*. The right side can be paid using identical
first moments for each grid translate, with no mixing of grid shifts. -/
theorem halo_failure_prob {Y : Tile → Ω → ℝ} {o : Tile} {R K : ℕ} {β h : ℝ} (hh : 0 < h)
    (hi : ∀ u ∈ square o (R+K), Integrable (Y u) μ)
    (hn : ∀ u ∈ square o (R+K), ∀ᵐ x ∂μ, 0 ≤ Y u x)
    (hm : ∀ u ∈ square o (R+K), ∫ x, Y u x ∂μ ≤ β) :
    μ.real {x | h < ∑ u ∈ square o (R+K), Y u x} ≤ (square o (R+K)).card * β / h := by
  let Q := square o (R+K)
  let F (x : Ω) := ∑ u ∈ Q, Y u x
  have hint : Integrable F μ := integrable_finsetSum Q hi
  have nn : 0 ≤ᵐ[μ] F := by
    filter_upwards [(ae_ball_iff (Q.countable_toSet)).mpr hn] with x hx using Finset.sum_nonneg hx
  have total : ∫ x, F x ∂μ ≤ Q.card*β := by
    dsimp [F]; rw [integral_finsetSum Q hi]; exact (Finset.sum_le_sum hm).trans_eq (by simp [Q])
  rw [le_div_iff₀ hh,mul_comm]
  apply le_trans _ total
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg nn hint h)
  have sub : {x | h < F x} ⊆ {x | h ≤ F x} := fun x (hx : h < F x) => (show h ≤ F x from hx.le)
  exact mul_le_mul_of_nonneg_left (measureReal_mono sub) hh.le

end
end E101.Weld
