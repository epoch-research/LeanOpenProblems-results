import Submission.HN.R16Radian
import Submission.HN.P6Aux.Profiles

/-! Real-angle approximate masks from the annular interface give a pointwise
anti-sixty exact mask and conull restriction of the *original* coloring.
No weak limits or new independent choice of a plane coloring are inputs. -/
noncomputable section
namespace R16Radian
open MeasureTheory Measure Set Filter Function
open scoped Topology ENNReal Real

variable [MeasurableSpace Circle] [BorelSpace Circle]
variable (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

private lemma haarHoleLimit {S : ℕ → Set ℝ} (hS : ∀ n, NullMeasurableSet (S n) m)
    (h : Tendsto (fun n ↦ m.real (S n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ (arg ⁻¹' S n)) atTop (𝓝 0) := by
  have h' : Tendsto (fun n ↦ m (S n)) atTop (𝓝 0) := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top m _),
      Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  simpa only [measure_arg_preimage μ (hS _), mul_zero] using
    ENNReal.Tendsto.const_mul h' (a := τ⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))))

variable {κ : Type*}

/-- At a root `x`, each positive sign choice excludes both fixed rim colors
on almost every point admitting a sum of opposite directions. -/
structure ExactOutput (x : ℂ) (c : ℂ → κ) (hue : Bool → κ) (b : Circle → Bool) : Prop where
  measurable : Measurable b
  flip : ∀ u, b (R*u) = !(b u)
  avoid : ∀ᵐ z : ℂ, z ∈ R16Mask.oppositeSums b → ∀ i, c (x+z) ≠ hue i

/-- Compactness and selection on the multiplicative circle; `holes` is normalized first. -/
theorem circle_masks {B : Bool → ℕ → Set Circle} (hm : ∀ i n, NullMeasurableSet (B i n) μ)
    (hd : ∀ n, ∀ᵐ u ∂μ, u ∈ B false n → u ∉ B true n)
    (hh : Tendsto (fun n ↦ μ ((B false n ∪ B true n)ᶜ)) atTop (𝓝 0))
    (hr : ∀ i n, ∀ᵐ u ∂μ, u ∈ B i n → R*u ∉ B i n)
    {x : ℂ} {xn : ℕ → ℂ} (hx : Tendsto xn atTop (𝓝 x)) {c : ℂ → κ} {hue : Bool → κ}
    (hc : ∀ i, NullMeasurableSet {z | c z = hue i} volume)
    (ha : ∀ i n, ∀ᵐ p ∂μ.prod μ, p.1 ∈ B i n → c (xn n+R16Mask.rimSum p) ≠ hue i) :
    ∃ g : Bool → Circle → ℝ, ∃ b : Circle → Bool, R16Mask.BinaryRim μ g c hue x b := by
  let f (i : Bool) (n : ℕ) := R16Mask.bit (B i n)
  have hf (i : Bool) (n : ℕ) : HNProfile.UnitMass μ (f i n) :=
    ⟨aestronglyMeasurable_const.indicator₀ (hm i n), .of_forall (R16Mask.bit_bounds _)⟩
  obtain ⟨φ,hφ,g,hg⟩ := HNProfile.exists_tests_subseq (fun _ : Bool ↦ Circle) (fun _ ↦ μ) f hf
  refine ⟨g, R16Mask.exists_binary_of_masks (A := fun i n ↦ B i (φ n))
    (fun i n ↦ hm _ _) (fun n ↦ hd _) (hh.comp hφ.tendsto_atTop)
    (fun i n ↦ hr _ _) (fun i ↦ ⟨(hg i).1.meas,(hg i).1.range⟩) (fun i ↦ (hg i).2)
    (hx.comp hφ.tendsto_atTop) hc (fun i n ↦ ha i _)⟩

/-- Angle-window API even for a nonperiodic representation. `hr` uses the true successor
represented on `Ioc (-π) π`. No approximation at the branch cut is needed. -/
theorem binary_of_wrapped {A : Bool → ℕ → Set ℝ} (hm : ∀ i n, NullMeasurableSet (A i n) m)
    (hd : ∀ n, ∀ᵐ a ∂m, a ∈ A false n → a ∉ A true n)
    (hh : Tendsto (fun n ↦ m.real ((A false n ∪ A true n)ᶜ)) atTop (𝓝 0))
    (hr : ∀ i n, ∀ᵐ a ∂m, a ∈ A i n → arg (Circle.exp (a+Real.pi/3)) ∉ A i n)
    {x : ℂ} {xn : ℕ → ℂ} (hx : Tendsto xn atTop (𝓝 x)) {c : ℂ → κ} {hue : Bool → κ}
    (hc : ∀ i, NullMeasurableSet {z | c z = hue i} volume)
    (ha : ∀ i n, ∀ᵐ p ∂m.prod m, p.1 ∈ A i n →
      c (xn n+(Circle.exp p.1:ℂ)+(Circle.exp p.2:ℂ)) ≠ hue i) :
    ∃ g : Bool → Circle → ℝ, ∃ b : Circle → Bool, R16Mask.BinaryRim μ g c hue x b := by
  let B (i : Bool) (n : ℕ) := arg ⁻¹' A i n
  apply circle_masks μ (B := B)
  · exact fun i n ↦ (hm i n).preimage (arg_qmp μ)
  · exact fun n ↦ (ae_arg_iff μ).mp (hd n)
  · exact haarHoleLimit μ (fun n ↦ ((hm false n).union (hm true n)).compl) hh
  · intro i n
    filter_upwards [(ae_arg_iff μ).mp (hr i n)] with u hu
    rw [Circle.exp_add, arg, Circle.exp_arg, mul_comm] at hu
    exact hu
  · exact hx
  · exact hc
  · intro i n
    filter_upwards [(ae_pair_arg_iff μ).mp (ha i n)] with p hp
    simpa [B, R16Mask.rimSum, add_assoc, Prod.map_def, arg, Circle.exp_arg] using hp

/-- Standard interface for periodic traces (rotation expressed by addition on the line). -/
theorem binary_of_periodic {A : Bool → ℕ → Set ℝ} (hm : ∀ i n, NullMeasurableSet (A i n) m)
    (hper : ∀ i n, Periodic (fun a ↦ a ∈ A i n) (2*Real.pi))
    (hd : ∀ n, ∀ᵐ a ∂m, a ∈ A false n → a ∉ A true n)
    (hh : Tendsto (fun n ↦ m.real ((A false n ∪ A true n)ᶜ)) atTop (𝓝 0))
    (hr : ∀ i n, ∀ᵐ a ∂m, a ∈ A i n → a+Real.pi/3 ∉ A i n)
    {x : ℂ} {xn : ℕ → ℂ} (hx : Tendsto xn atTop (𝓝 x)) {c : ℂ → κ} {hue : Bool → κ}
    (hc : ∀ i, NullMeasurableSet {z | c z = hue i} volume)
    (ha : ∀ i n, ∀ᵐ p ∂m.prod m, p.1 ∈ A i n →
      c (xn n+(Circle.exp p.1:ℂ)+(Circle.exp p.2:ℂ)) ≠ hue i) :
    ∃ g : Bool → Circle → ℝ, ∃ b : Circle → Bool, R16Mask.BinaryRim μ g c hue x b := by
  apply binary_of_wrapped μ hm hd hh _ hx hc ha
  intro i n
  filter_upwards [hr i n] with a h ha hb
  exact h ha ((periodic_arg_exp (hper i n) _).mp hb)

omit [BorelSpace Circle] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
/-- Forget the fractional weights once the two forbidden hue sets are determined. -/
theorem exactOutput {g : Bool → Circle → ℝ} {b : Circle → Bool} {x : ℂ} {c : ℂ → κ} {hue : Bool → κ}
    (h : R16Mask.BinaryRim μ g c hue x b) : ExactOutput x c hue b :=
  ⟨h.measurable, h.flip, h.oppositeAvoids⟩

end R16Radian
