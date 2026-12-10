import Submission.HN.P6Aux.Profiles

/-!
# Weak–strong exclusion for annular palettes

`HN5.Pairing.annular_pairing` transfers exclusion on `(A × S) × V` to exclusion
on `A × V` after integrating the weak limit over the finite radial measure on `S`.
`scalar_pairing` does the same for a test depending only on `A`. The strong tests
may be signed: we pair the weak sequence with the absolute value of the limit.
The `_unitMass` corollaries supply integrability on finite windows automatically.
There are no geometric hypotheses or assumptions about individual radial slices.
-/

noncomputable section
open MeasureTheory Measure Filter Topology HNProfile

namespace HN5.Pairing

section WeakStrong
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Exclusion is closed under a weak-* limit of unit weights and a strong `L¹` limit
of real tests. The nonnegative test `|b|` prevents cancellation of signed values. -/
theorem mul_eq_zero_of_weak_strong {hn bn : ℕ → X → ℝ} {h b : X → ℝ}
    (ht : Tests μ hn h) (hhn : ∀ n, UnitMass μ (hn n)) (hh : UnitMass μ h)
    (hbn : ∀ n, Integrable (bn n) μ) (hb : Integrable b μ)
    (hL : Tendsto (fun n ↦ ∫ x, |bn n x - b x| ∂μ) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ x ∂μ, hn n x * bn n x = 0) : ∀ᵐ x ∂μ, h x * b x = 0 := by
  have pos {u : X → ℝ} (hu : UnitMass μ u) : 0 ≤ᵐ[μ] fun x ↦ u x * |b x| :=
    hu.range.mono fun _ hx ↦ mul_nonneg hx.1 (abs_nonneg _)
  have bound (n : ℕ) : (∫ x, hn n x * |b x| ∂μ) ≤ ∫ x, |bn n x - b x| ∂μ := by
    apply integral_mono_ae ((hhn n).test_integrable hb.abs) ((hbn n).sub hb).abs
    filter_upwards [(hhn n).range, hz n] with x hx h0
    rcases mul_eq_zero.mp h0 with hu | hv
    · simp [hu]
    · simpa [hv] using mul_le_of_le_one_left (abs_nonneg (b x)) hx.2
  have lim := squeeze_zero (fun n ↦ integral_nonneg_of_ae (pos (hhn n))) bound hL
  have heq := tendsto_nhds_unique (ht _ hb.abs) lim
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (pos hh) (hh.test_integrable hb.abs)).mp heq
  filter_upwards [hzero] with x hx
  simpa only [Pi.zero_apply, mul_eq_zero, abs_eq_zero] using hx

private theorem unitMass_fst {u : X → ℝ} (hu : UnitMass μ u) :
    UnitMass (μ.prod ν) (fun z : X × Y ↦ u z.1) :=
  ⟨hu.meas.comp_fst, quasiMeasurePreserving_fst.tendsto_ae hu.range⟩

/-- Adding an independent variable preserves weak-* test convergence: integrate
any joint `L¹` test in the new variable first. -/
theorem tests_comp_fst [SFinite μ] [SFinite ν] {hn : ℕ → X → ℝ} {h : X → ℝ}
    (ht : Tests μ hn h) (hhn : ∀ n, UnitMass μ (hn n)) (hh : UnitMass μ h) :
    Tests (μ.prod ν) (fun n (z : X × Y) ↦ hn n z.1) (fun z ↦ h z.1) := by
  intro w hw
  have pair {u : X → ℝ} (hu : UnitMass μ u) :
      (∫ z, u z.1 * w z ∂μ.prod ν) = ∫ x, u x * (∫ y, w (x, y) ∂ν) ∂μ := by
    rw [integral_prod _ ((unitMass_fst hu).test_integrable hw)]
    simp only [integral_const_mul]
  simp only [pair (hhn _), pair hh]
  exact ht _ hw.integral_prod_left

end WeakStrong

section Radial
variable {A S V : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace V]
variable {μ : Measure A} {ρ : Measure S} {ν : Measure V}

/-- A radial-independent factor can be taken outside the radial integral of an
a.e. zero product. The conclusion is on `A`, not just on `A × S`. -/
theorem radial_mul_eq_zero [SFinite ρ] {h : A × S → ℝ} {p : A → ℝ}
    (hz : ∀ᵐ x ∂μ.prod ρ, h x * p x.1 = 0) :
    ∀ᵐ a ∂μ, (∫ s, h (a, s) ∂ρ) * p a = 0 := by
  filter_upwards [ae_ae_of_ae_prod hz] with a ha
  rw [← integral_mul_const]
  exact integral_eq_zero_of_ae ha

/-- Scalar exclusion, for instance when the strong sequence consists of angular
palette-membership indicators on the annulus. -/
theorem scalar_pairing [IsFiniteMeasure ρ] {hn gn : ℕ → A × S → ℝ}
    {h : A × S → ℝ} {p : A → ℝ}
    (ht : Tests (μ.prod ρ) hn h) (hhn : ∀ n, UnitMass (μ.prod ρ) (hn n))
    (hh : UnitMass (μ.prod ρ) h) (hgn : ∀ n, Integrable (gn n) (μ.prod ρ))
    (hp : Integrable p μ)
    (hL : Tendsto (fun n ↦ ∫ x, |gn n x - p x.1| ∂μ.prod ρ) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ x ∂μ.prod ρ, hn n x * gn n x = 0) :
    ∀ᵐ a ∂μ, (∫ s, h (a, s) ∂ρ) * p a = 0 :=
  radial_mul_eq_zero (mul_eq_zero_of_weak_strong ht hhn hh hgn (hp.comp_fst ρ) hL hz)

/-- Reindex a triple product to put the radial variable last, without changing the measure. -/
private theorem swap_right (μ : Measure A) (ρ : Measure S) (ν : Measure V)
    [SFinite μ] [SFinite ρ] [SFinite ν] :
    MeasurePreserving (fun z : (A × S) × V ↦ ((z.1.1, z.2), z.1.2))
      ((μ.prod ρ).prod ν) ((μ.prod ν).prod ρ) :=
  ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ρ) (ν := ν))).comp
      (measurePreserving_prodAssoc μ ρ ν))

/-- Two-angle exclusion: the actual neighbor `Bn` lives on `(A × S) × V`, but
its strong limit `B` depends only on `(a,v)`. The radial marginal of the weak
limit therefore excludes `B` almost everywhere for the **joint** angle measure. -/
theorem annular_pairing [SFinite μ] [IsFiniteMeasure ρ] [SFinite ν]
    {hn : ℕ → A × S → ℝ} {h : A × S → ℝ} {Bn : ℕ → (A × S) × V → ℝ} {B : A × V → ℝ}
    (ht : Tests (μ.prod ρ) hn h) (hhn : ∀ n, UnitMass (μ.prod ρ) (hn n))
    (hh : UnitMass (μ.prod ρ) h) (hBn : ∀ n, Integrable (Bn n) ((μ.prod ρ).prod ν))
    (hB : Integrable B (μ.prod ν))
    (hL : Tendsto (fun n ↦ ∫ z, |Bn n z - B (z.1.1, z.2)| ∂(μ.prod ρ).prod ν) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ z ∂(μ.prod ρ).prod ν, hn n z.1 * Bn n z = 0) :
    ∀ᵐ q ∂μ.prod ν, (∫ s, h (q.1, s) ∂ρ) * B q = 0 := by
  have hB' : Integrable (fun z : (A × S) × V ↦ B (z.1.1, z.2)) ((μ.prod ρ).prod ν) :=
    (swap_right μ ρ ν).integrable_comp_of_integrable (hB.comp_fst ρ)
  have hzero := mul_eq_zero_of_weak_strong (tests_comp_fst ht hhn hh)
    (fun n ↦ unitMass_fst (hhn n)) (unitMass_fst hh) hBn hB' hL hz
  have hslice : ∀ᵐ z ∂(μ.prod ν).prod ρ, h (z.1.1, z.2) * B z.1 = 0 :=
    (swap_right μ ν ρ).quasiMeasurePreserving.tendsto_ae hzero
  exact radial_mul_eq_zero (h := fun z : (A × V) × S ↦ h (z.1.1, z.2)) hslice

/-- Finite-window scalar pairing in the `UnitMass` palette API. -/
theorem scalar_pairing_unitMass [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    {hn gn : ℕ → A × S → ℝ} {h : A × S → ℝ} {p : A → ℝ}
    (ht : Tests (μ.prod ρ) hn h) (hhn : ∀ n, UnitMass (μ.prod ρ) (hn n))
    (hh : UnitMass (μ.prod ρ) h) (hgn : ∀ n, UnitMass (μ.prod ρ) (gn n)) (hp : UnitMass μ p)
    (hL : Tendsto (fun n ↦ ∫ x, |gn n x - p x.1| ∂μ.prod ρ) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ x ∂μ.prod ρ, hn n x * gn n x = 0) :
    ∀ᵐ a ∂μ, (∫ s, h (a, s) ∂ρ) * p a = 0 :=
  scalar_pairing ht hhn hh (fun n ↦ ((hgn n).memLp 1).integrable le_rfl)
    ((hp.memLp 1).integrable le_rfl) hL hz

/-- Finite-window two-angle pairing for unit-bounded neighbor hues and limits.
For a general bounded measurable signed `B`, use `annular_pairing` with `Integrable.of_bound`. -/
theorem annular_pairing_unitMass [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {hn : ℕ → A × S → ℝ} {h : A × S → ℝ} {Bn : ℕ → (A × S) × V → ℝ} {B : A × V → ℝ}
    (ht : Tests (μ.prod ρ) hn h) (hhn : ∀ n, UnitMass (μ.prod ρ) (hn n))
    (hh : UnitMass (μ.prod ρ) h) (hBn : ∀ n, UnitMass ((μ.prod ρ).prod ν) (Bn n))
    (hB : UnitMass (μ.prod ν) B)
    (hL : Tendsto (fun n ↦ ∫ z, |Bn n z - B (z.1.1, z.2)| ∂(μ.prod ρ).prod ν) atTop (𝓝 0))
    (hz : ∀ n, ∀ᵐ z ∂(μ.prod ρ).prod ν, hn n z.1 * Bn n z = 0) :
    ∀ᵐ q ∂μ.prod ν, (∫ s, h (q.1, s) ∂ρ) * B q = 0 :=
  annular_pairing ht hhn hh (fun n ↦ ((hBn n).memLp 1).integrable le_rfl)
    ((hB.memLp 1).integrable le_rfl) hL hz

end Radial
end HN5.Pairing
