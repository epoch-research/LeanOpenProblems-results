import FormalConjecturesUtil

/-! # Coordinate sampling and evaluation of finite observables

We use independent `(inactive | active with a uniform colour)` choices.  Cylinder
expectations in the resulting (possibly infinite) product reduce to ordinary sums
with the product of point-mass weights.
-/

noncomputable section
namespace Erdos66.Sampler
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Inactive has probability `1-q`; each active colour has probability `q / #α`. -/
def mass (q : ℝ) : Option α → ℝ
  | none => 1 - q
  | some _ => q / Fintype.card α

omit [Nonempty α] in
lemma mass_nonneg {q : ℝ} (hq : q ∈ Set.Icc 0 1) (a : Option α) : 0 ≤ mass q a := by
  cases a with
  | none => exact sub_nonneg.mpr hq.2
  | some i => exact div_nonneg hq.1 (Nat.cast_nonneg _)

lemma sum_mass (q : ℝ) : ∑ a : Option α, mass q a = 1 := by
  rw [Fintype.sum_option]
  simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp; ring

/-- The probability mass function for a single context. -/
def draw (q : ℝ) (hq : q ∈ Set.Icc 0 1) : PMF (Option α) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (mass q a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mass_nonneg hq a), sum_mass, ENNReal.ofReal_one])

@[simp] lemma draw_apply {q : ℝ} (hq : q ∈ Set.Icc 0 1) (a : Option α) :
    draw q hq a = ENNReal.ofReal (mass q a) := rfl

section finiteObservables
variable {I J : Type*} {Z : I → Type*} [∀ i, MeasurableSpace (Z i)]
    [∀ i, MeasurableSingletonClass (Z i)] [∀ i, Fintype (Z i)]
    (P : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (P i)] [Fintype J] [DecidableEq J]

/-- Expectations in the infinite product taken only at selected coordinates. -/
lemma integral_cylinder (sel : J → I) (hsel : Function.Injective sel)
    (F : ((j : J) → Z (sel j)) → ℝ) :
    (∫ ω, F (fun j ↦ ω (sel j)) ∂(infinitePi P)) =
    ∑ zs : (j : J) → Z (sel j), (∏ j, (P (sel j)).real {zs j}) * F zs := by
  rw [← integral_map (φ := fun (x : ∀ i, Z i) j ↦ x (sel j)) (Measurable.aemeasurable (by fun_prop))
    (measurable_of_countable F).aestronglyMeasurable,
    Measure.map_infinitePi_infinitePi_of_inj hsel, infinitePi_eq_pi,
    integral_fintype Integrable.of_finite]
  congr 1; ext x
  simp [measureReal_def, pi_singleton, ENNReal.toReal_prod]

/-- An event on finitely many coordinates. -/
lemma measureReal_cylinder (sel : J → I) (hsel : Function.Injective sel)
    (A : Set ((j : J) → Z (sel j))) :
    (infinitePi P).real {ω | (fun j ↦ ω (sel j)) ∈ A} =
    ∑ zs : (j : J) → Z (sel j), (∏ j, (P (sel j)).real {zs j}) * A.indicator 1 zs := by
  let f (ω : ∀ i, Z i) (j : J) := ω (sel j)
  have h := integral_cylinder P sel hsel (A.indicator (1 : ((j : J) → Z (sel j)) → ℝ))
  have hmf : Measurable f := by dsimp [f]; fun_prop
  have heq : (fun ω : ∀ i, Z i ↦ A.indicator (1 : ((j : J) → Z (sel j)) → ℝ) (f ω)) =
      (f ⁻¹' A).indicator (1 : ((i : I) → Z i) → ℝ) := by
    ext ω
    by_cases hh : f ω ∈ A <;> simp [Set.indicator, hh]
  change (∫ ω, A.indicator (1 : ((j : J) → Z (sel j)) → ℝ) (f ω) ∂infinitePi P) = _ at h
  rw [heq, integral_indicator (hmf (Set.to_countable _).measurableSet)] at h
  change (infinitePi P).real (f ⁻¹' A) = _
  simpa [MeasureTheory.setIntegral_const] using h

end finiteObservables

/-- Open the `Erdos66.Sampler` scope when using product laws of inactive-or-colour
variables.  Their state spaces are discrete. -/
scoped instance optionMeas {β : Type*} : MeasurableSpace (Option β) := ⊤
scoped instance optionDiscrete {β : Type*} : DiscreteMeasurableSpace (Option β) := ⟨fun _ ↦ trivial⟩

section masks
variable {V : Type*} (B : V → Type*) [∀ v, Fintype (B v)] [∀ v, Nonempty (B v)]
    (q : V → ℝ) (hq : ∀ v, q v ∈ Set.Icc 0 1)

/-- Infinite product law for all raw contexts. -/
def law : Measure ((v : V) → Option (B v)) :=
  infinitePi fun v ↦ (draw (α := B v) (q v) (hq v)).toMeasure

instance : IsProbabilityMeasure (law B q hq) := by unfold law; infer_instance

lemma atom (v : V) (a : Option (B v)) :
    (law B q hq).real {ω | ω v = a} = mass (q v) a := by
  let P i := (draw (α := B i) (q i) (hq i)).toMeasure
  change ((infinitePi P) ((fun ω ↦ ω v) ⁻¹' {a})).toReal = _
  rw [← map_apply (measurable_pi_apply v) (measurableSet_singleton _), infinitePi_map_eval]
  simp [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_ofReal (mass_nonneg (hq v) _)]

lemma atom_pair {v w : V} (hvw : v ≠ w) (a : Option (B v)) (b : Option (B w)) :
    (law B q hq).real {ω | ω v = a ∧ ω w = b} = mass (q v) a * mass (q w) b := by
  let P i := (draw (α := B i) (q i) (hq i)).toMeasure
  change ((infinitePi P) ((fun ω ↦ (ω v,ω w)) ⁻¹' ({a} ×ˢ {b}))).toReal = _
  rw [← map_apply (by fun_prop) ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    infinitePi_map_eval_prod hvw, prod_prod]
  simp [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mass_nonneg (hq v) _), ENNReal.toReal_ofReal (mass_nonneg (hq w) _)]

end masks
end Erdos66.Sampler
