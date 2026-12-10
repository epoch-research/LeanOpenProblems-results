import Submission.E101.Stationary.StripCounts

/-!
# Offset kernels with static marks

The mark space only has a measurable structure. The new lab sees the
push-forward by `(h,z) ↦ (h + v(z)*g₁ - g₂, z)`. All interval geometry
below is pointwise measure theory; the covariance itself may hold only a.e.
There is no finiteness assumption on the mass of the entire height axis.
-/

namespace E101.Stationary
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- The mark is unrestricted, even if its space is noncompact. -/
def offsetSlab (a b : ℝ) : Set (ℝ × A) := Prod.fst ⁻¹' Ico a b

theorem measurableSet_offsetSlab (a b : ℝ) : MeasurableSet (offsetSlab (A := A) a b) :=
  measurableSet_Ico.preimage measurable_fst

/-- Static-mark lattice shear (old lab to new lab). -/
def offsetShear (v : A → ℝ) (g : ℤ × ℤ) (p : ℝ × A) : ℝ × A :=
  (p.1 + v p.2 * g.1 - g.2, p.2)

@[fun_prop] theorem measurable_offsetShear {v : A → ℝ} (hv : Measurable v) (g : ℤ × ℤ) :
    Measurable (offsetShear v g) := by unfold offsetShear; fun_prop

private theorem measurable_mark {B : Type*} [MeasurableSpace B] {w : A → B} (hw : Measurable w) :
    Measurable (fun p : ℝ × A => w p.2) := hw.comp measurable_snd

/-- An extended count, valid even when the total mass of the strip is infinite. -/
def stripMass (m : Measure (ℝ × A)) (w : A → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in offsetSlab a b, w p.2 ∂m

@[fun_prop] theorem measurable_stripMass (ν : Kernel Ω (ℝ × A)) {w : A → ℝ≥0∞}
    (hw : Measurable w) (a b : ℝ) : Measurable fun x => stripMass (ν x) w a b := by
  simp only [stripMass, ← lintegral_indicator (measurableSet_offsetSlab a b)]
  exact (Measure.measurable_lintegral ((measurable_mark hw).indicator (measurableSet_offsetSlab a b))).comp ν.measurable

open scoped Classical in
/-- Conversion for enumerated atoms, e.g. one atom per wire representative.
No summability or globally finite counting measure is required. -/
theorem stripMass_sum_dirac {J : Type*} (p : J → ℝ × A) {w : A → ℝ≥0∞}
    (hw : Measurable w) (a b : ℝ) :
    stripMass (Measure.sum fun j => Measure.dirac (p j)) w a b =
      ∑' j, if (p j).1 ∈ Ico a b then w (p j).2 else 0 := by
  rw [stripMass, ← lintegral_indicator (measurableSet_offsetSlab _ _), lintegral_sum_measure]
  apply tsum_congr; intro j
  rw [lintegral_dirac' _ ((measurable_mark hw).indicator (measurableSet_offsetSlab _ _))]
  by_cases hj : (p j).1 ∈ Ico a b <;> simp [offsetSlab, Set.indicator, hj]

theorem stripMass_mono (m : Measure (ℝ × A)) (w : A → ℝ≥0∞) {a b c d : ℝ}
    (h : Ico a b ⊆ Ico c d) : stripMass m w a b ≤ stripMass m w c d :=
  lintegral_mono_set (preimage_mono h)

theorem stripMass_split (m : Measure (ℝ × A)) (w : A → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    stripMass m w a c = stripMass m w a b + stripMass m w b c := by
  have hu : offsetSlab (A := A) a c = offsetSlab a b ∪ offsetSlab b c :=
    congrArg (Prod.fst ⁻¹' ·) (Ico_union_Ico_eq_Ico hab hbc).symm
  rw [stripMass, hu]
  exact lintegral_union (measurableSet_offsetSlab b c) (Disjoint.preimage _ Ico_disjoint_Ico_same)

/-- Vertical covariance has the *plus* sign on the original interval ends. -/
theorem stripMass_map_vertical (m : Measure (ℝ × A)) {v : A → ℝ} (hv : Measurable v)
    {w : A → ℝ≥0∞} (hw : Measurable w) (k : ℤ) (a b : ℝ) :
    stripMass (m.map (offsetShear v (0,k))) w a b = stripMass m w (k+a) (k+b) := by
  have he : offsetShear v (0,k) ⁻¹' offsetSlab a b = offsetSlab (k+a) (k+b) := by
    ext p; simp only [offsetSlab, mem_preimage, offsetShear, Int.cast_zero, mul_zero, add_zero, mem_Ico]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [stripMass, setLIntegral_map (measurableSet_offsetSlab _ _) (measurable_mark hw) (measurable_offsetShear hv _), he]; rfl

/-- Uniform inner and outer comparisons from the speed bound. Atoms at
`a`, `b`, and atoms of speed `±1` need no exceptional treatment. -/
theorem stripMass_map_horizontal (m : Measure (ℝ × A)) {v : A → ℝ} (hv : Measurable v)
    (hv₁ : ∀ z, |v z| ≤ 1) {w : A → ℝ≥0∞} (hw : Measurable w) (a b : ℝ) :
    stripMass m w (a+1) (b-1) ≤ stripMass (m.map (offsetShear v (1,0))) w a b ∧
    stripMass (m.map (offsetShear v (1,0))) w a b ≤ stripMass m w (a-1) (b+1) := by
  simp only [stripMass, setLIntegral_map (measurableSet_offsetSlab _ _) (measurable_mark hw) (measurable_offsetShear hv _)]
  constructor <;> apply lintegral_mono_set <;> intro p hp <;>
    simp only [offsetSlab, mem_preimage, offsetShear, Int.cast_one, mul_one, Int.cast_zero, sub_zero, mem_Ico] at * <;>
    constructor <;> linarith [hp.1, hp.2, (abs_le.mp (hv₁ p.2)).1, (abs_le.mp (hv₁ p.2)).2]

/-- Unit-offset first mark marginal: restrict the **mean** measure to the
unit strip before projecting. Projecting the entire offset axis would in
general give an infinite measure. -/
def stripMarkMarginal (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) : Measure A :=
  ((μ.bind ν).restrict (offsetSlab 0 1)).map Prod.snd

theorem lintegral_stripMarkMarginal (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) {w : A → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ z, w z ∂stripMarkMarginal μ ν) = ∫⁻ x, stripMass (ν x) w 0 1 ∂μ := by
  rw [stripMarkMarginal, lintegral_map hw measurable_snd, ← lintegral_indicator (measurableSet_offsetSlab 0 1),
    Measure.lintegral_bind ν.measurable.aemeasurable (((measurable_mark hw).indicator (measurableSet_offsetSlab 0 1)).aemeasurable)]
  simp only [lintegral_indicator (measurableSet_offsetSlab 0 1), stripMass]

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

/-- Geometric transport and the *unweighted* bounded-strip first moment.
Local finiteness for every bounded height range on a common conull set is
a consequence. Pair ergodicity is supplied separately, only for limits. -/
structure IsStripKernel (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) (v : A → ℝ) : Prop where
  measurable_speed : Measurable v
  speed_bound : ∀ z, |v z| ≤ 1
  map_shift : ∀ g : ℤ × ℤ, ∀ᵐ x ∂μ, ν (g +ᵥ x) = (ν x).map (offsetShear v g)
  moment : ∀ a b : ℝ, (∫⁻ x, ν x (offsetSlab a b) ∂μ) < ∞

namespace IsStripKernel
variable (K : IsStripKernel μ ν v)
include K

theorem ae_finite (a b : ℝ) : ∀ᵐ x ∂μ, ν x (offsetSlab a b) < ∞ :=
  ae_lt_top (ν.measurable_coe (measurableSet_offsetSlab a b)) (K.moment a b).ne

theorem ae_locallyFinite : ∀ᵐ x ∂μ, ∀ a b : ℝ, ν x (offsetSlab a b) < ∞ := by
  filter_upwards [ae_all_iff.2 (fun n : ℕ => K.ae_finite (-n) n)] with x hx a b
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-a) b)
  exact (measure_mono (preimage_mono (Ico_subset_Ico (by linarith [le_max_left (-a) b])
    (le_trans (le_max_right (-a) b) hn.le)))).trans_lt (hx n)

theorem finite_markMarginal : IsFiniteMeasure (stripMarkMarginal μ ν) := by
  constructor
  simpa only [stripMarkMarginal, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.bind_apply (measurableSet_offsetSlab _ _) ν.measurable.aemeasurable] using K.moment 0 1

/-- Even unbounded nonnegative static weights can be used if their weighted
first moments on all bounded strips are finite. -/
def countsOfMoment {w : A → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∀ a b, (∫⁻ x, stripMass (ν x) w a b ∂μ) < ∞) : StripCounts μ where
  mass a b x := stripMass (ν x) w a b
  meas a b := (measurable_stripMass ν hw a b).aemeasurable
  moment := hfin
  mono h := ae_of_all _ fun x => stripMass_mono (ν x) w h
  split hab hbc := ae_of_all _ fun x => stripMass_split (ν x) w hab hbc
  vertical k a b := (K.map_shift (0,k)).mono fun x hx => by
    rw [hx, stripMass_map_vertical _ K.measurable_speed hw]
  sandwich a b := (K.map_shift (1,0)).mono fun x hx => by
    rw [hx]; exact stripMass_map_horizontal _ K.measurable_speed K.speed_bound hw a b

theorem weighted_moment {w : A → ℝ≥0∞} {B : ℝ≥0∞} (hB : B < ∞) (hb : ∀ z, w z ≤ B) (a b : ℝ) :
    (∫⁻ x, stripMass (ν x) w a b ∂μ) < ∞ := by
  calc
    _ ≤ ∫⁻ x, B * ν x (offsetSlab a b) ∂μ := lintegral_mono fun x =>
      (lintegral_mono (μ := (ν x).restrict (offsetSlab a b)) (fun p => hb p.2)).trans_eq (setLIntegral_const _ _)
    _ = _ := lintegral_const_mul B (ν.measurable_coe (measurableSet_offsetSlab a b))
    _ < ∞ := ENNReal.mul_lt_top hB (K.moment a b)

/-- Bounded nonnegative marking: no additional moment hypothesis. -/
def counts {w : A → ℝ≥0∞} (hw : Measurable w) {B : ℝ≥0∞} (hB : B < ∞) (hb : ∀ z, w z ≤ B) : StripCounts μ :=
  K.countsOfMoment hw (K.weighted_moment hB hb)

end IsStripKernel
end
end E101.Stationary
