import Submission.E101.Weld.TileEndpoint
import Submission.E101.Weld.TileRates

/-! # A common high-probability event, not a union bound over places

Minimal probabilistic interface: local list/density/template quality a.e.,
and a nonnegative observable on each halo tile that dominates the bad bill
and has small mean. The latter may use the full untruncated crossing sample.
No stochastic hypotheses on any transition matrix or its prime support. -/
namespace E101.Weld
open MeasureTheory Finset Local Matrix
open scoped Classical
noncomputable section
variable {Ω W P I τ K L : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Field K] [NumberField K] [Field L] {m : ℕ} [NeZero m] {φ : K →+* L}
  {A η loss β : ℝ} {s r N e b d R : ℕ} {o : Tile} {C : Catalogue τ I K m}

/-- `C.exceptions` is the same at every radius when the menu is fixed. The
event can even be chosen solely from a measurable **majorant** of the bill.
There is no measurability premise about choosing a discrepant prime or a
reference seed. -/
theorem weld_event {D : Ω → Patch W P} {G : Ω → Tile → Bool} (J : ∀ x, Atlas (D x) A s (G x) C φ)
    (run : ∀ᵐ x ∂μ, (D x).Run A s (G x) r N e d R η) (broad : C.Broad b) (cost : m*b ≤ e)
    (positive : 0 < η) (ht : 0 < loss) (hlt : loss < 1) (hb : 0 ≤ β)
    (rate : 9*(Patch.haloFactor d:ℝ)*β ≤ η*loss^2) (Y : Tile → Ω → ℝ)
    (meas : ∀ u ∈ square o (R+Patch.halo d R), Measurable (Y u))
    (integr : ∀ u ∈ square o (R+Patch.halo d R), Integrable (Y u) μ)
    (dom : ∀ᵐ x ∂μ, ∀ u ∈ square o (R+Patch.halo d R), (D x).weight s (G x) u ≤ Y u x)
    (mean : ∀ u ∈ square o (R+Patch.halo d R), ∫ x, Y u x ∂μ ≤ β) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-loss ≤ μ.real E ∧ ∀ᵐ x ∂μ, x ∈ E →
      let Z := (D x).kept s (G x) o R d η
      (1-loss)*(square o R).card ≤ Z.card ∧ r*Z.card ≤ (Z.biUnion ((D x).rows s)).card ∧
      ∃ w ∈ Z, ∀ z ∈ Z, G x z = true ∧
        (∃ c : L, c ≠ 0 ∧ ((J x).changeTo w z : Mat m L) = c • ((J x).relative w z : Mat m K).map φ) ∧
        ∀ p ∉ C.exceptions, Match (p.valuation K) ((J x).relative w z : Mat m K) := by
  let Q := square o (R+Patch.halo d R)
  let fail := {x | η*(loss*(square o R).card) < 9 * ∑ u ∈ Q, Y u x}
  have mf : MeasurableSet fail := measurableSet_lt measurable_const (measurable_const.mul (Q.measurable_fun_sum meas))
  have nn u (hu : u ∈ Q) : ∀ᵐ x ∂μ, 0 ≤ Y u x := dom.mono fun x hx => ((D x).weight_nn _ _ _).trans (hx u hu)
  have bound : μ.real fail ≤ loss := Patch.rare_unpaid positive ht hb rate integr nn mean
  refine ⟨failᶜ,mf.compl,by rw [probReal_compl_eq_one_sub mf]; linarith,?_⟩
  filter_upwards [dom,run] with x hx H pass
  have paid : (D x).Paid s (G x) o R d η loss :=
    (mul_le_mul_of_nonneg_left (sum_le_sum hx) (by norm_num : (0:ℝ) ≤ 9)).trans (le_of_not_gt pass)
  obtain ⟨w,hw⟩ := H.reference hlt paid
  exact ⟨H.population paid,H.kept_rows,w,hw,fun z hz => ⟨H.good hz,(J x).all_places H broad cost hw hz⟩⟩

end
end E101.Weld
