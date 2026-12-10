import Mathlib

/-! Stationary maximal-rank reduction over an ergodic base.
Choose one rational proper flat on a stationary extension so that no higher-rank
proper rational flat can occur with positive probability on *any* extension.
Optimization is only over probability laws on a single product space.
-/

noncomputable section
namespace E101MaxFlat24
open Set MeasureTheory MeasureTheory.Measure Filter Function ProbabilityTheory
open scoped ENNReal
variable {G X F : Type*} [MeasurableSpace X] [MeasurableSpace F]

/-- Simultaneous ergodicity; invariance modulo null is tested for each generator
separately. The family need not contain any single ergodic transformation. -/
def JointErgodic (μ : Measure X) (T : G → X → X) : Prop := ∀ s : Set X,
    MeasurableSet s → (∀ g, T g ⁻¹' s =ᵐ[μ] s) → (∀ᵐ x ∂μ, x ∈ s) ∨ ∀ᵐ x ∂μ, x ∉ s

theorem eq_of_absolutelyContinuous {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : G → X → X} (he : JointErgodic μ T) (hm : ∀ g, MeasurePreserving (T g) μ μ)
    (hn : ∀ g, MeasurePreserving (T g) ν ν) (hac : ν ≪ μ) : ν = μ := by
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating (f := ν.rnDeriv μ) (l := ae μ)
    MeasurableSet (fun s hs => he _ (measurable_rnDeriv _ _ hs) fun g => by
      filter_upwards [(hn g).rnDeriv_comp_aeEq (hm g)] with x hx
      exact propext (show ν.rnDeriv μ (T g x) ∈ s ↔ ν.rnDeriv μ x ∈ s from hx ▸ Iff.rfl))
  have hh : ν = c • μ := by
    ext s hs
    calc
      ν s = ∫⁻ x in s, ν.rnDeriv μ x ∂μ := (setLIntegral_rnDeriv hac _).symm
      _ = ∫⁻ _ in s, c ∂μ := lintegral_congr_ae (hc.filter_mono (ae_mono Measure.restrict_le_self))
      _ = (c • μ) s := by simp
  have h1 := congrArg (fun η : Measure X => η univ) hh
  simpa [show c = 1 by simpa using h1.symm] using hh

/-- Transport a stationary measure by a Borel factor with an a.e. intertwining
law. Used for both the selected projection and later flats from other extensions. -/
theorem push_preserving {Y : Type*} [MeasurableSpace Y] {ν : Measure X} {f : X → Y}
    {T : X → X} {S : Y → Y} (hT : MeasurePreserving T ν ν) (hf : Measurable f)
    (hS : Measurable S) (hcomm : S ∘ f =ᵐ[ν] f ∘ T) :
    MeasurePreserving S (ν.map f) (ν.map f) := by
  refine ⟨hS, ?_⟩
  rw [Measure.map_map hS hf, Measure.map_congr hcomm, ← Measure.map_map hf hT.measurable, hT.map_eq]

/-- Restriction to an event invariant modulo null and renormalization commute with
each of the preserving transformations, even uncountably many of them. -/
theorem cond_preserving {ν : Measure X} {T : X → X} {E : Set X} (hT : MeasurePreserving T ν ν)
    (hE : MeasurableSet E) (he : T ⁻¹' E =ᵐ[ν] E) : MeasurePreserving T ν[|E] ν[|E] := by
  apply MeasurePreserving.smul_measure
  simpa only [Measure.restrict_congr_set he] using hT.restrict_preimage hE

def IsLift (μ : Measure X) (U : G → X × F → X × F) (ν : Measure (X × F)) : Prop :=
    IsProbabilityMeasure ν ∧ ν.map Prod.fst = μ ∧ ∀ g, MeasurePreserving (U g) ν ν

/-- The ergodic base marginal is *unchanged* under conditioning an extension
on a positive invariant event. -/
theorem cond_lift {μ : Measure X} [IsProbabilityMeasure μ] {T : G → X → X} {U : G → X × F → X × F}
    {ν : Measure (X × F)} (hl : IsLift μ U ν) (he : JointErgodic μ T)
    (hT : ∀ g, MeasurePreserving (T g) μ μ) (hfac : ∀ g, T g ∘ Prod.fst = Prod.fst ∘ U g)
    {E : Set (X × F)} (hE : MeasurableSet E) (hE' : ν E ≠ 0) (hinv : ∀ g, U g ⁻¹' E =ᵐ[ν] E) :
    IsLift μ U ν[|E] := by
  obtain ⟨hpro, hm, hs⟩ := hl
  have : IsProbabilityMeasure ν[|E] := cond_isProbabilityMeasure hE'
  have hp : ∀ g, MeasurePreserving (U g) ν[|E] ν[|E] := fun g => cond_preserving (hs g) hE (hinv g)
  refine ⟨this, ?_, hp⟩
  have : IsProbabilityMeasure (ν[|E].map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  apply eq_of_absolutelyContinuous he hT (fun g => push_preserving (hp g) measurable_fst (hT g).measurable (EventuallyEq.of_eq (hfac g)))
  rw [← hm]
  exact (Measure.absolutelyContinuous_restrict.smul_left _).map measurable_fst

variable (r : F → ℕ) (good : F → Prop)

def layer (j : ℕ) : Set (X × F) := {z | good z.2 ∧ r z.2 = j}

/-- Existence of one constant-rank stationary maximal member. The last assertion
is stronger than a no-enlargement statement *in that law*: it holds for every
joining, including a pushforward of any further stationary extension. -/
theorem exists_maxRank {μ : Measure X} [IsProbabilityMeasure μ] {T : G → X → X}
    (he : JointErgodic μ T) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (U : G → X × F → X × F) (hU : ∀ g, Measurable (U g))
    (hfac : ∀ g, T g ∘ Prod.fst = Prod.fst ∘ U g)
    (hm : Measurable r) (hg : MeasurableSet {f | good f})
    (hr_inv : ∀ g z, r (U g z).2 = r z.2) (hg_inv : ∀ g z, good (U g z).2 ↔ good z.2)
    {D : ℕ} (hD : ∀ f, good f → r f ≤ D) (u : F) (hu : good u) (hfix : ∀ g x, (U g (x,u)).2 = u) :
    ∃ (j : ℕ) (ν : Measure (X × F)), IsLift μ U ν ∧ (∀ᵐ z ∂ν, z ∈ layer r good j) ∧
      ∀ {ξ : Measure (X × F)}, IsLift μ U ξ → ∀ᵐ z ∂ξ, good z.2 → r z.2 ≤ j := by
  classical
  let C (j : ℕ) := ∃ ξ : Measure (X × F), IsLift μ U ξ ∧ ξ (layer r good j) ≠ 0
  have hlayer (j : ℕ) : MeasurableSet (layer (X := X) r good j) :=
    (measurable_snd hg).inter (measurableSet_eq_fun (hm.comp measurable_snd) measurable_const)
  have hz : C (r u) := by
    let f (x : X) := (x,u)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    have hp : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
    refine ⟨μ.map f, ⟨hp, ?_, ?_⟩, ?_⟩
    · rw [Measure.map_map measurable_fst hf]; exact Measure.map_id
    · intro g
      apply push_preserving (hT g) hf (hU g)
      apply EventuallyEq.of_eq
      funext x
      exact Prod.ext (congrFun (hfac g) (f x)).symm (hfix g x)
    · have hall : f ⁻¹' layer r good (r u) = univ := by ext x; simp [f,layer,hu]
      rw [Measure.map_apply hf (hlayer _), hall, measure_univ]; exact one_ne_zero
  let j := Nat.findGreatest C D
  obtain ⟨ξ, hξ, hpos⟩ := Nat.findGreatest_spec (hD _ hu) hz
  let E := layer (X := X) r good j
  have hstep (g : G) : U g ⁻¹' E = E := by
    ext z; exact (hg_inv g z).and ((hr_inv g z) ▸ Iff.rfl)
  refine ⟨j, ξ[|E], cond_lift hξ he hT hfac (hlayer j) hpos (fun g => EventuallyEq.of_eq (hstep g)), ?_, ?_⟩
  · exact (Measure.AbsolutelyContinuous.rfl.smul_left ((ξ E)⁻¹)).ae_le (ae_restrict_mem (μ := ξ) (hlayer j))
  · intro θ hθ
    have hnull (l : ℕ) : ∀ᵐ z ∂θ, z ∈ layer r good l → l ≤ j := by
      by_cases hc : θ (layer r good l) = 0
      · exact (measure_eq_zero_iff_ae_notMem.mp hc).mono fun _ hh he => (hh he).elim
      · by_cases hl : l ≤ D
        · exact ae_of_all _ fun _ _ => Nat.le_findGreatest hl ⟨θ,hθ,hc⟩
        · exact ae_of_all _ fun z ⟨hG, hR⟩ => (hl (hR ▸ hD _ hG)).elim
    filter_upwards [ae_all_iff.mpr hnull] with z hz
    exact fun hgz => hz (r z.2) ⟨hgz,rfl⟩

end E101MaxFlat24
