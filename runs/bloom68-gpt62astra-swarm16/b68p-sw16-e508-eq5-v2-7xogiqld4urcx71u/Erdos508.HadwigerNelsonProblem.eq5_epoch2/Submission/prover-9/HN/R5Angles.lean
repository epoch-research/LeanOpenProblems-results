import Submission.HN.HNSumNull

/-!
# Transport of a physical angle palette to the multiplicative unit circle

`m` is **unnormalized** Lebesgue measure restricted to `(-π, π]`. Its probability
normalization `mNorm` is the law of `argCircle` under any Borel Haar probability on `Circle`.
The canonical transport is `circlePalette P v = P (argCircle v)`, with no choice of a Borel
representative. Both one- and two-angle a.e. assertions transport without measurability
requirements on their predicates. Use `open scoped HNSumNull` for the default Borel instances.
-/

noncomputable section
namespace R5Angles

open Set Filter MeasureTheory Measure
open scoped Real ENNReal

/-- Unnormalized radian measure on the principal interval. -/
abbrev m : Measure ℝ := volume.restrict (Ioc (-π) π)

/-- The physical unit vector at angle `θ`, in multiplicative circle coordinates. -/
abbrev u (θ : ℝ) : Circle := Circle.exp θ

/-- Probability normalization of `m`, expressed using the angular law of `HNSumNull`. -/
abbrev mNorm : Measure ℝ := HNSumNull.angleLaw (-π)

theorem mNorm_eq_smul : mNorm = (ENNReal.ofReal (2 * π))⁻¹ • m := by
  simp only [mNorm, HNSumNull.angleLaw, HNSumNull.turn, m, two_mul, neg_add_cancel_left]

theorem m_absolutelyContinuous_mNorm : m ≪ mNorm := by
  rw [mNorm_eq_smul]
  exact absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

theorem mNorm_absolutelyContinuous_m : mNorm ≪ m := by
  rw [mNorm_eq_smul]
  exact smul_absolutelyContinuous

/-- Mathlib's principal argument on the circle; its value at `-1` is `π`, not `-π`. -/
def argCircle (v : Circle) : ℝ := Complex.arg (v : ℂ)

@[simp] theorem exp_argCircle (v : Circle) : Circle.exp (argCircle v) = v := Circle.exp_arg v

theorem argCircle_mem (v : Circle) : argCircle v ∈ Ioc (-π) π := Complex.arg_mem_Ioc _

theorem argCircle_exp_of_mem {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) :
    argCircle (Circle.exp θ) = θ := Circle.arg_exp hθ.1 hθ.2

theorem ae_argCircle_exp : argCircle ∘ Circle.exp =ᵐ[m] id :=
  (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hθ ↦ argCircle_exp_of_mem hθ

theorem argCircle_exp_toIocMod (θ : ℝ) :
    argCircle (Circle.exp θ) = toIocMod Real.two_pi_pos (-π) θ := by
  simpa only [argCircle, Circle.coe_exp] using Complex.arg_exp_mul_I θ

/-- The positive 60-degree rotation. -/
def R : Circle := Circle.exp (π / 3)

theorem exp_argCircle_add (a : ℝ) (v : Circle) :
    Circle.exp (argCircle v + a) = Circle.exp a * v := by rw [Circle.exp_add, exp_argCircle, mul_comm]

/-- Transport a palette (or any angle-indexed data) using the canonical representative in `(-π,π]`. -/
def circlePalette {β : Type*} (P : ℝ → β) (v : Circle) : β := P (argCircle v)

section BorelCircle
variable [MeasurableSpace Circle] [BorelSpace Circle]

@[fun_prop] theorem measurable_argCircle : Measurable argCircle := by unfold argCircle; fun_prop

variable (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- Principal argument pushes Haar *probability* to the normalized radian law, not to `m`. -/
theorem measurePreserving_argCircle : MeasurePreserving argCircle μ mNorm := by
  refine ⟨measurable_argCircle, ?_⟩
  calc
    μ.map argCircle = (mNorm.map Circle.exp).map argCircle :=
      congrArg (fun ν : Measure Circle ↦ ν.map argCircle) (HNSumNull.measurePreserving_exp μ (-π)).map_eq.symm
    _ = mNorm.map (argCircle ∘ Circle.exp) := Measure.map_map measurable_argCircle Circle.exp.continuous.measurable
    _ = mNorm.map id := Measure.map_congr (mNorm_absolutelyContinuous_m.ae_le ae_argCircle_exp)
    _ = mNorm := Measure.map_id

theorem quasiMeasurePreserving_argCircle : QuasiMeasurePreserving argCircle μ m :=
  (measurePreserving_argCircle μ).quasiMeasurePreserving.mono_right mNorm_absolutelyContinuous_m

theorem quasiMeasurePreserving_exp : QuasiMeasurePreserving Circle.exp m μ :=
  (HNSumNull.measurePreserving_exp μ (-π)).quasiMeasurePreserving.mono_left m_absolutelyContinuous_mNorm

/-- Arbitrary (not necessarily measurable) predicates have the same a.e. truth value. -/
theorem ae_argCircle_iff (q : ℝ → Prop) : (∀ᵐ v ∂μ, q (argCircle v)) ↔ ∀ᵐ θ ∂m, q θ := by
  refine ⟨fun h ↦ ?_, (quasiMeasurePreserving_argCircle μ).ae⟩
  filter_upwards [(quasiMeasurePreserving_exp μ).ae h, ae_argCircle_exp] with θ hθ he
  exact (show argCircle (Circle.exp θ) = θ from he) ▸ hθ

theorem ae_exp_iff (q : Circle → Prop) : (∀ᵐ θ ∂m, q (Circle.exp θ)) ↔ ∀ᵐ v ∂μ, q v := by
  refine ⟨fun h ↦ ?_, (quasiMeasurePreserving_exp μ).ae⟩
  simpa only [exp_argCircle] using (quasiMeasurePreserving_argCircle μ).ae h

/-- Two *independent* angles. The statement is product-a.e., not just iterated a.e. -/
theorem ae_prod_argCircle_iff (q : ℝ → ℝ → Prop) :
    (∀ᵐ p ∂μ.prod μ, q (argCircle p.1) (argCircle p.2)) ↔ ∀ᵐ p ∂m.prod m, q p.1 p.2 := by
  have ha := quasiMeasurePreserving_argCircle μ
  have he := quasiMeasurePreserving_exp μ
  refine ⟨fun h ↦ ?_, (QuasiMeasurePreserving.prodMap ha ha).ae⟩
  filter_upwards [(QuasiMeasurePreserving.prodMap he he).ae h,
    (quasiMeasurePreserving_fst (μ := m) (ν := m)).ae ae_argCircle_exp,
    (quasiMeasurePreserving_snd (μ := m) (ν := m)).ae ae_argCircle_exp] with p hp h₁ h₂
  change q (argCircle (Circle.exp p.1)) (argCircle (Circle.exp p.2)) at hp
  rwa [show argCircle (Circle.exp p.1) = p.1 from h₁, show argCircle (Circle.exp p.2) = p.2 from h₂] at hp

theorem ae_prod_exp_iff (q : Circle → Circle → Prop) :
    (∀ᵐ p ∂m.prod m, q (u p.1) (u p.2)) ↔ ∀ᵐ p ∂μ.prod μ, q p.1 p.2 := by
  simpa only [u, exp_argCircle] using (ae_prod_argCircle_iff μ (fun θ φ ↦ q (u θ) (u φ))).symm

/-- Nullity equivalence for arbitrary sets, including non-Borel sets. -/
theorem measure_preimage_argCircle_eq_zero_iff (s : Set ℝ) : μ (argCircle ⁻¹' s) = 0 ↔ m s = 0 := by
  simpa only [measure_eq_zero_iff_ae_notMem, mem_preimage] using (ae_argCircle_iff μ (fun θ ↦ θ ∉ s))

theorem nullMeasurableSet_preimage_argCircle_iff (s : Set ℝ) :
    NullMeasurableSet (argCircle ⁻¹' s) μ ↔ NullMeasurableSet s m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage (quasiMeasurePreserving_argCircle μ)⟩
  apply (h.preimage (quasiMeasurePreserving_exp μ)).congr
  filter_upwards [ae_argCircle_exp] with θ hθ
  change (argCircle (Circle.exp θ) ∈ s) = (θ ∈ s)
  rw [show argCircle (Circle.exp θ) = θ from hθ]

/-- Add `a` in the physical angle coordinate, wrapping the second endpoint back into `(-π,π]`. -/
theorem ae_rotation_iff {β : Type*} (P : ℝ → β) (D : β → β → Prop) (a : ℝ) :
    (∀ᵐ v ∂μ, D (circlePalette P v) (circlePalette P (Circle.exp a * v))) ↔
      ∀ᵐ θ ∂m, D (P θ) (P (argCircle (Circle.exp (θ + a)))) := by
  simpa only [circlePalette, exp_argCircle_add] using
    ae_argCircle_iff μ (fun θ ↦ D (P θ) (P (argCircle (Circle.exp (θ + a)))))

theorem ae_R_step_iff_toIocMod {β : Type*} (P : ℝ → β) (D : β → β → Prop) :
    (∀ᵐ v ∂μ, D (circlePalette P v) (circlePalette P (R * v))) ↔
      ∀ᵐ θ ∂m, D (P θ) (P (toIocMod Real.two_pi_pos (-π) (θ + π / 3))) := by
  simpa only [R, argCircle_exp_toIocMod] using ae_rotation_iff μ P D (π / 3)

theorem aemeasurable_circlePalette {β : Type*} [MeasurableSpace β] {P : ℝ → β}
    (hP : AEMeasurable P m) : AEMeasurable (circlePalette P) μ :=
  hP.comp_quasiMeasurePreserving (quasiMeasurePreserving_argCircle μ)

/-- The four hypotheses on a circle palette needed by the R5 list obstruction.
They can be used independently; no measurability of `c` is part of this transport. -/
structure CircleFacts {κ : Type*} (μ : Measure Circle) (x : ℂ) (c : ℂ → κ)
    (Q : Circle → Set κ) : Prop where
  fibers : ∀ k, NullMeasurableSet {v | k ∈ Q v} μ
  double : ∀ᵐ v ∂μ, ∃ a ∈ Q v, ∃ b ∈ Q v, a ≠ b
  sum : ∀ᵐ p ∂μ.prod μ, c (x + (p.1 : ℂ) + (p.2 : ℂ)) ∉ Q p.1
  step : ∀ᵐ v ∂μ, Disjoint (Q v) (Q (R * v))

omit [BorelSpace Circle] in
/-- The same sum exclusion in the root-plus-`sumMap` convention of `HNSumNull`. -/
theorem CircleFacts.sumMap {κ : Type*} {μ : Measure Circle} {x : ℂ} {c : ℂ → κ} {Q : Circle → Set κ}
    (h : CircleFacts μ x c Q) : ∀ᵐ p ∂μ.prod μ, c (x + HNSumNull.sumMap p) ∉ Q p.1 := by
  simpa only [HNSumNull.sumMap, add_assoc] using h.sum

/-- Canonical Set-valued palette on the circle, retaining fibers, two distinct hues, the
ordered two-point sum exclusion and positive-rotation disjointness. Specialize `κ := Fin 5`
and `μ := HNSumNull.circleHaar` for R5. -/
theorem circlePalette_spec {κ : Type*} (x : ℂ) (c : ℂ → κ) (P : ℝ → Set κ)
    (hP : ∀ k, NullMeasurableSet {θ | k ∈ P θ} m)
    (hp2 : ∀ᵐ θ ∂m, ∃ a ∈ P θ, ∃ b ∈ P θ, a ≠ b)
    (hsum : ∀ᵐ p ∂m.prod m, c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P p.1)
    (hstep : ∀ᵐ θ ∂m, Disjoint (P θ) (P (argCircle (Circle.exp (θ + π / 3))))) :
    CircleFacts μ x c (circlePalette P) where
  fibers k := (hP k).preimage (quasiMeasurePreserving_argCircle μ)
  double := (quasiMeasurePreserving_argCircle μ).ae hp2
  sum := by
    simpa only [circlePalette, exp_argCircle] using
      (ae_prod_argCircle_iff μ (fun θ φ ↦ c (x + (Circle.exp θ : ℂ) + (Circle.exp φ : ℂ)) ∉ P θ)).mpr hsum
  step := (ae_rotation_iff μ P Disjoint (π / 3)).mpr hstep

/-- Fiberwise version for a Finset palette, using its actual cardinality. -/
theorem circlePalette_finset_of_fibers {κ : Type*} (x : ℂ) (c : ℂ → κ) (P : ℝ → Finset κ)
    (hP : ∀ k, NullMeasurableSet {θ | k ∈ P θ} m) (hp2 : ∀ᵐ θ ∂m, 2 ≤ (P θ).card)
    (hsum : ∀ᵐ p ∂m.prod m, c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P p.1)
    (hstep : ∀ᵐ θ ∂m, Disjoint (P θ) (P (argCircle (Circle.exp (θ + π / 3))))) :
    CircleFacts μ x c (fun v ↦ (P (argCircle v) : Set κ)) :=
  circlePalette_spec μ x c (fun θ ↦ (P θ : Set κ)) hP
    (hp2.mono fun _ h ↦ Finset.one_lt_card.mp h) hsum (hstep.mono fun _ h ↦ Finset.disjoint_coe.mpr h)

/-- Finite five-hue palettes can instead be given directly as a.e.-measurable maps. For
an a.e. equality `(P θ).card = 2`, use `hcard.mono (fun _ h ↦ h.ge)` as `hp2`. -/
theorem circlePalette_finset_spec (x : ℂ) (c : ℂ → Fin 5) (P : ℝ → Finset (Fin 5))
    (hP : AEMeasurable P m) (hp2 : ∀ᵐ θ ∂m, 2 ≤ (P θ).card)
    (hsum : ∀ᵐ p ∂m.prod m, c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P p.1)
    (hstep : ∀ᵐ θ ∂m, Disjoint (P θ) (P (argCircle (Circle.exp (θ + π / 3))))) :
    CircleFacts μ x c (fun v ↦ (P (argCircle v) : Set (Fin 5))) :=
  circlePalette_finset_of_fibers μ x c P (fun k ↦
    hP.nullMeasurableSet_preimage ({s : Finset (Fin 5) | k ∈ s}.to_countable.measurableSet)) hp2 hsum hstep

end BorelCircle

/-- The decoded palette agrees a.e. with the original, even for arbitrary angle-indexed data. -/
theorem ae_circlePalette_exp {β : Type*} (P : ℝ → β) : circlePalette P ∘ Circle.exp =ᵐ[m] P :=
  ae_argCircle_exp.fun_comp P

/-- Exact periodicity removes wrapping pointwise, for any real angle (not just on the interval). -/
theorem periodic_apply_argCircle_exp {β : Type*} {P : ℝ → β} (hper : Function.Periodic P (2 * π))
    (θ : ℝ) : P (argCircle (Circle.exp θ)) = P θ := by
  rw [argCircle_exp_toIocMod, ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-π) θ]
  exact hper.sub_zsmul_eq _

open scoped HNSumNull in
/-- Adding any angle and reducing to the principal representative preserves the unnormalized
measure `m` as a measure on `ℝ`. The map need not be injective on all of `ℝ`. -/
theorem measurePreserving_wrappedAdd (a : ℝ) :
    MeasurePreserving (fun θ : ℝ ↦ argCircle (Circle.exp (θ + a))) m m := by
  have h := (measurePreserving_argCircle HNSumNull.circleHaar).comp
    ((measurePreserving_mul_right HNSumNull.circleHaar (Circle.exp a)).comp
      (HNSumNull.measurePreserving_exp HNSumNull.circleHaar (-π)))
  have hn : MeasurePreserving (fun θ : ℝ ↦ argCircle (Circle.exp (θ + a))) mNorm mNorm := by
    simpa only [Function.comp_def, Circle.exp_add] using h
  have hm : ENNReal.ofReal (2 * π) • mNorm = m := by
    rw [mNorm_eq_smul, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  simpa only [hm] using hn.smul_measure (ENNReal.ofReal (2 * π))

/-- For a nonnegative shift of at most one turn, **a.e.** agreement with the next turn is
enough, and need only hold for `m`-a.e. base angle. No global periodic representative is needed. -/
theorem ae_wrappedAdd_eq_of_ae_period {β : Type*} {P : ℝ → β}
    (hper : ∀ᵐ t ∂m, P (t + 2 * π) = P t) {a : ℝ} (ha : a ∈ Icc 0 (2 * π)) :
    (fun θ ↦ P (argCircle (Circle.exp (θ + a)))) =ᵐ[m] fun θ ↦ P (θ + a) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -π) (b := π)),
    (measurePreserving_wrappedAdd a).quasiMeasurePreserving.ae hper] with θ hθ hp
  change P (argCircle (Circle.exp (θ + a)) + 2 * π) = P (argCircle (Circle.exp (θ + a))) at hp
  by_cases ht : θ + a ≤ π
  · rw [argCircle_exp_of_mem ⟨by linarith [hθ.1, ha.1], ht⟩]
  · have hθ' : θ + a - 2 * π ∈ Ioc (-π) π := ⟨by linarith, by linarith [hθ.2, ha.2]⟩
    rw [← Circle.periodic_exp.sub_eq (θ + a), argCircle_exp_of_mem hθ'] at hp ⊢
    simpa only [sub_add_cancel] using hp.symm

/-- Unwrapped physical step iff Haar rotation step, assuming just that the next turn agrees
a.e. with the principal turn. Pointwise periodicity supplies `ae_of_all _ hper` instead. -/
theorem ae_R_step_iff_of_ae_period [MeasurableSpace Circle] [BorelSpace Circle]
    (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {β : Type*} (P : ℝ → β)
    (D : β → β → Prop) (hper : ∀ᵐ t ∂m, P (t + 2 * π) = P t) :
    (∀ᵐ v ∂μ, D (circlePalette P v) (circlePalette P (R * v))) ↔ ∀ᵐ θ ∂m, D (P θ) (P (θ + π / 3)) := by
  rw [R, ae_rotation_iff μ P D]
  apply eventually_congr
  filter_upwards [ae_wrappedAdd_eq_of_ae_period hper
    (show π / 3 ∈ Icc 0 (2 * π) from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)] with θ h
  exact iff_of_eq (congrArg (D (P θ)) h)

end R5Angles
