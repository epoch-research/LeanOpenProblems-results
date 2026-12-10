import Submission.E101.Model.PairCoupling

/-! # Exceptional directions for the finite tests

The blind budget is charged only on the sphere, and to the annihilator of a
*whole carrier*. An individual feature can have many more blind directions.
Purity removes those only a.e., with the direction fixed before the mark.
-/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Set Radial Stationary.JetSample
noncomputable section
variable {b : ℕ}

/-- Boundary coefficients invisible to a linear subspace of features. -/
def blindSet (W : Submodule ℝ (Coeff b)) : Set (Fiber (Coeff b)) :=
  {x | x ∉ finitePart ∧ ∀ z ∈ W, dotProduct z x.val = 0}

theorem measurableSet_blindSet (W : Submodule ℝ (Coeff b)) : MeasurableSet (blindSet W) := by
  have h : IsClosed (⋂ z : W, {x : Fiber (Coeff b) | dotProduct z.val x.val = 0}) :=
    isClosed_iInter fun z => isClosed_eq ((linearRead z.val).continuous_of_finiteDimensional.comp
      continuous_subtype_val) continuous_const
  change MeasurableSet (finitePartᶜ ∩ {x : Fiber (Coeff b) | ∀ z ∈ W, dotProduct z x.val = 0})
  exact measurableSet_finitePart.compl.inter (by simpa only [iInter_ofPred, Subtype.forall] using h.measurableSet)

theorem blindSet_outside (W : Submodule ℝ (Coeff b)) : blindSet W ⊆ finitePartᶜ := fun _ h => h.1

/-- The only common annihilator of two spanning carriers is zero, which
is not on the sphere. This includes the zero-dimensional chart. -/
theorem disjoint_blindSet {W U : Submodule ℝ (Coeff b)} (span : W ⊔ U = ⊤) :
    Disjoint (blindSet W) (blindSet U) := by
  refine disjoint_left.mpr fun x hx hy => hx.1 ?_
  have mem : x.val ∈ W ⊔ U := span ▸ Submodule.mem_top
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp mem
  have orth : dotProduct x.val x.val = 0 := by
    calc dotProduct x.val x.val = dotProduct (v+w) x.val := by rw [e]
         _ = 0 := by rw [add_dotProduct,hx.2 v hv,hy.2 w hw,add_zero]
  have hz := dotProduct_self_eq_zero.mp orth
  change 0 < 1 - ‖x.val‖; simp [hz]

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {S : FitLaw.RowLaw R A b}

/-- For a typical mark, sampled blindness agrees a.e. in the coefficient
law with whole-carrier blindness. No regularity of a choice of couplings is
needed: Fubini here uses only the prescribed coefficient marginal. -/
theorem PureCarriers.ae_blindSet (C : PureCarriers S) (i : Fin 4) [SFinite (S.μ i)]
    (k : Measure (Fiber (Coeff b))) [SFinite k] : ∀ᵐ a ∂S.μ i, ∀ᵐ x ∂k,
      (x ∉ finitePart ∧ dotProduct (S.feature i a) x.val = 0) ↔ x ∈ blindSet (C.carrier i) := by
  let W := C.carrier i
  have m : Measurable (fun u : A i × Fiber (Coeff b) => dotProduct (S.feature i u.1) u.2.val) :=
    (continuous_fst.dotProduct continuous_snd).measurable.comp
      (((S.mFeature i).comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  apply (ae_ae_comm (p := fun a x => (x ∉ finitePart ∧ dotProduct (S.feature i a) x.val = 0) ↔ x ∈ blindSet W) ?_).mpr
  · apply ae_of_all; intro x
    rcases C.null_or_all i x.val with h | h
    · filter_upwards [C.mem_ae i] with a ha
      exact ⟨fun hx => ⟨hx.1,h⟩,fun hx => ⟨hx.1,h _ ha⟩⟩
    · filter_upwards [h,C.mem_ae i] with a hne ha
      exact ⟨fun hx => (hne hx.2).elim,fun hx => ⟨hx.1,hx.2 _ ha⟩⟩
  · exact ((measurable_snd measurableSet_finitePart.compl).inter (measurableSet_eq_fun m measurable_const)).iff
      (measurable_snd (measurableSet_blindSet W))

/-- Total readback for measurable tests; only its values on the open finite
part will be used to identify any coefficient. -/
@[fun_prop] theorem measurable_unscale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] : Measurable (unscale (V := V)) :=
  continuous_height.measurable.inv.smul measurable_subtype_coe

/-- A finite coefficient specifies the actual finite scalar tag. -/
theorem reads_of_mem_finitePart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V →ₗ[ℝ] ℝ} {x : Fiber V} {y : Scalar} (h : Reads T x y) (hx : x ∈ finitePart) :
    y = finite (T (unscale x)) := (reads_finite_iff T _ y).mp (by rwa [finite_unscale hx])

/-- Finiteness of a tag at infinity implies blindness, not conversely. -/
theorem finite_or_annihilates_of_reads {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V →ₗ[ℝ] ℝ} {x : Fiber V} {y : Scalar} (h : Reads T x y) (hy : y ∈ finitePart) :
    x ∈ finitePart ∨ T x.val = 0 := by
  rcases finite_or_boundary x with ⟨v,rfl⟩ | ⟨e,rfl⟩
  · exact Or.inl (height_finite_pos _)
  · right
    change 0 < 1 - ‖y.val‖ at hy
    rcases lt_trichotomy (T e.val) 0 with hn | he | hp
    · simp [(reads_boundary_neg hn _).mp h] at hy
    · exact he
    · simp [(reads_boundary_pos hp _).mp h] at hy

end
end E101.Model
