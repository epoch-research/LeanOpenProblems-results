import Submission.HN.HNM.Basic

/-! # Bounded colour profiles

Use one Hilbert space for the whole plane. The reference measure `weight` is finite
and has exactly the area-null sets. Represent the weak topology by the Riesz weak dual:
`mass` is literally evaluation at a fixed Hilbert vector. `Coord.field` is a measurable
representative clipped on an exceptional null set so its pointwise bounds are unconditional.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace HNM.Profiles
noncomputable section

abbrev weight : Measure ℂ := (volume : Measure ℂ).toFinite
abbrev Hilb := Lp ℝ 2 weight
abbrev Dual := WeakDual ℝ Hilb

def repr (w : Dual) : Hilb := (InnerProductSpace.toDual ℝ Hilb).symm (WeakDual.toStrongDual w)

def ofHilb (a : Hilb) : Dual := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Hilb a)

@[simp] theorem repr_ofHilb (a : Hilb) : repr (ofHilb a) = a :=
  (InnerProductSpace.toDual ℝ Hilb).symm_apply_apply _

theorem repr_eval (w : Dual) (h : Hilb) : ⟪repr w, h⟫_ℝ = w h :=
  InnerProductSpace.toDual_symm_apply

def mass (w : Dual) {s : Set ℂ} (hs : MeasurableSet s) : ℝ :=
  w (indicatorConstLp 2 hs (measure_ne_top weight s) (1 : ℝ))

theorem continuous_mass {s : Set ℂ} (hs : MeasurableSet s) : Continuous (mass · hs) :=
  WeakDual.eval_continuous _

theorem mass_eq (w : Dual) {s : Set ℂ} (hs : MeasurableSet s) :
    mass w hs = ∫ x in s, repr w x ∂weight := by
  rw [mass, ← repr_eval, real_inner_comm, L2.inner_indicatorConstLp_one]

def bounded : Set Dual := {w | ∀ᵐ x ∂weight, 0 ≤ repr w x ∧ repr w x ≤ 1}

private theorem int_repr (w : Dual) : Integrable (repr w) weight :=
  (Lp.memLp (repr w)).integrable (by norm_num)

theorem mem_bounded_iff (w : Dual) : w ∈ bounded ↔
    ∀ s : Set ℂ, ∀ hs : MeasurableSet s, 0 ≤ mass w hs ∧ mass w hs ≤ weight.real s := by
  constructor
  · intro hw s hs
    change ∀ᵐ x ∂weight, 0 ≤ repr w x ∧ repr w x ≤ 1 at hw
    rw [mass_eq]
    refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae (hw.mono fun _ h => h.1)), ?_⟩
    simpa using setIntegral_mono_ae (int_repr w).integrableOn
      (integrable_const (μ := weight) (1 : ℝ)).integrableOn (hw.mono fun _ h => h.2)
  · intro h
    have h₁ := ae_nonneg_of_forall_setIntegral_nonneg (int_repr w) fun s hs _ =>
      (mass_eq w hs) ▸ (h s hs).1
    have h₂ := ae_le_of_forall_setIntegral_le (int_repr w) (integrable_const (μ := weight) (1 : ℝ))
      fun s hs _ => by simpa [mass_eq] using (h s hs).2
    exact h₁.and h₂

theorem isClosed_bounded : IsClosed bounded := by
  have eqn : bounded = ⋂ s : Set ℂ, ⋂ hs : MeasurableSet s,
      {w : Dual | 0 ≤ mass w hs ∧ mass w hs ≤ weight.real s} := by
    ext w; simp [mem_bounded_iff]
  rw [eqn]
  exact isClosed_iInter fun s => isClosed_iInter fun hs =>
    (isClosed_le continuous_const (continuous_mass hs)).inter (isClosed_le (continuous_mass hs) continuous_const)

theorem isCompact_bounded : IsCompact bounded := by
  let one : Hilb := Lp.const 2 weight (1 : ℝ)
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ Hilb) ‖one‖).of_isClosed_subset isClosed_bounded
  intro w hw
  change dist (WeakDual.toStrongDual w) 0 ≤ ‖one‖
  rw [dist_zero_right, ← (InnerProductSpace.toDual ℝ Hilb).symm.norm_map]
  apply Lp.norm_le_norm_of_ae_le (f := repr w)
  filter_upwards [hw, Lp.coeFn_const 2 weight (1 : ℝ)] with x hx he
  simpa [one, he, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

abbrev Coord := ↥bounded
instance : CompactSpace Coord := isCompact_iff_compactSpace.1 isCompact_bounded
instance : TopologicalSpace.MetrizableSpace Coord := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact WeakDual.metrizable_of_isCompact ℝ Hilb bounded isCompact_bounded

namespace Coord

def field (w : Coord) (x : ℂ) : ℝ := max 0 (min 1 (repr w.1 x))

theorem field_meas (w : Coord) : Measurable w.field :=
  measurable_const.max (measurable_const.min (Lp.stronglyMeasurable (repr w.1)).measurable)

theorem field_nonneg (w : Coord) (x : ℂ) : 0 ≤ w.field x := le_max_left ..

theorem field_le (w : Coord) (x : ℂ) : w.field x ≤ 1 := max_le (by norm_num) (min_le_left ..)

theorem norm_field (w : Coord) (x : ℂ) : ‖w.field x‖ ≤ 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (w.field_nonneg x)] using w.field_le x

theorem field_ae (w : Coord) : w.field  =ᵐ[weight] repr w.1 := by
  have hw : ∀ᵐ x ∂weight, 0 ≤ repr w.1 x ∧ repr w.1 x ≤ 1 := w.2
  exact hw.mono fun x ⟨h₁,h₂⟩ => by simp [field, min_eq_right h₂, max_eq_right h₁]

theorem mass_field (w : Coord) {s : Set ℂ} (hs : MeasurableSet s) :
    mass w.1 hs = ∫ x in s, w.field x ∂weight :=
  (mass_eq _ _).trans (integral_congr_ae (ae_restrict_of_ae w.field_ae.symm))

theorem integrable_field (w : Coord) {ν : Measure ℂ} [IsFiniteMeasure ν] : Integrable w.field ν :=
  Integrable.of_bound w.field_meas.aestronglyMeasurable 1 (.of_forall w.norm_field)

def positive (w : Coord) := {x | 0 < w.field x}

theorem positive_meas (w : Coord) : MeasurableSet w.positive := measurableSet_lt measurable_const w.field_meas

theorem mass_zero_iff (w : Coord) {s : Set ℂ} (hs : MeasurableSet s) :
    mass w.1 hs = 0 ↔ ∀ᵐ x ∂(volume : Measure ℂ), x ∈ w.positive → x ∉ s := by
  rw [w.mass_field hs, integral_eq_zero_iff_of_nonneg_ae (.of_forall w.field_nonneg) w.integrable_field,
    Filter.EventuallyEq, ae_restrict_iff' hs, ae_toFinite]
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · exact fun hp hs' => (ne_of_gt hp) (hx hs')
  · intro hs'
    exact le_antisymm (not_lt.1 fun hp => hx hp hs') (w.field_nonneg _)

def ofSet {A : Set ℂ} (hA : MeasurableSet A) : Coord := by
  let v : Hilb := indicatorConstLp 2 hA (measure_ne_top weight A) (1 : ℝ)
  refine ⟨ofHilb v, ?_⟩
  change ∀ᵐ x ∂weight, 0 ≤ repr (ofHilb v) x ∧ repr (ofHilb v) x ≤ 1
  rw [repr_ofHilb]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top weight A) (c := (1 : ℝ))] with x hx
  dsimp [v]; rw [hx]; by_cases h : x ∈ A <;> simp [h]

theorem field_ofSet {A : Set ℂ} (hA : MeasurableSet A) :
    (ofSet hA).field =ᵐ[volume] A.indicator (fun _ => (1 : ℝ)) := by
  rw [← ae_toFinite (μ := (volume : Measure ℂ))]
  apply (field_ae _).trans
  change ⇑(repr (ofHilb _)) =ᵐ[weight] _
  rw [repr_ofHilb]; exact indicatorConstLp_coeFn

theorem positive_ofSet {A : Set ℂ} (hA : MeasurableSet A) :
    (ofSet hA).positive =ᵐ[volume] A := by
  filter_upwards [field_ofSet hA] with x hx
  change (0 < (ofSet hA).field x) = (x ∈ A)
  rw [hx]; by_cases h : x ∈ A <;> simp [h]

end Coord

abbrev Profile (k : ℕ) := Fin k → Coord

def Covers {k : ℕ} (w : Profile k) := ∀ᵐ x ∂(volume : Measure ℂ), 1 ≤ ∑ i, (w i).field x

def feasible (S : CircleLaw) (k : ℕ) : Set (Profile k) :=
  {w | Covers w ∧ ∀ i, Clear S (w i).positive}

/-- Threshold rounding suffices: `Pack` does not require disjointness of its classes. -/
def round {S : CircleLaw} {k : ℕ} (w : ↥(feasible S k)) : Pack S k where
  A i := (w.1 i).positive
  meas i := (w.1 i).positive_meas
  cover := w.2.1.mono fun x hx => by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) (f := fun i => (w.1 i).field x) fun i _ => not_lt.1 (hn i)
    linarith
  clear := w.2.2

theorem clear_congr {S : CircleLaw} {A B : Set ℂ} (h : A =ᵐ[volume] B) (hc : Clear S A) : Clear S B := by
  filter_upwards [hc] with u hu
  filter_upwards [h, (measurePreserving_add_right volume u).quasiMeasurePreserving.ae h, hu] with x hx hy hh
  exact fun ⟨ha, hb⟩ => hh ⟨hx.mpr ha, hy.mpr hb⟩

def ofPack {S : CircleLaw} {k : ℕ} (P : Pack S k) : ↥(feasible S k) := by
  refine ⟨fun i => Coord.ofSet (P.meas i), ?_, fun i => clear_congr (Coord.positive_ofSet (P.meas i)).symm (P.clear i)⟩
  filter_upwards [P.cover, ae_all_iff.2 fun i => Coord.field_ofSet (P.meas i)] with x hx hall
  obtain ⟨i, hi⟩ := hx
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (Coord.ofSet (P.meas j)).field x)
    (fun j _ => Coord.field_nonneg _ _) (Finset.mem_univ i)
  simpa only [hall i, indicator_of_mem hi] using h

end
end HNM.Profiles
