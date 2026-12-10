import Submission.E101.Analysis.FitLawScalar

/-! # Typical spanning rows and promotion of scalar determinism

After discarding an arbitrary null set of true rows, a finite set of rows
still supplies spanning features. The rows are chosen in a *law*, not by
asserting that one pathwise sample avoids all null sets.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Set
noncomputable section

/-- No proper carrier contains the features of almost every mark in every role. -/
def EssentiallySpans {I V : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    [AddCommGroup V] [Module ℝ V] (μ : ∀ i, Measure (A i)) (z : ∀ i, A i → V) : Prop :=
  ∀ S : Submodule ℝ V, (∀ i, ∀ᵐ a ∂μ i, z i a ∈ S) → S = ⊤

/-- In particular, compressing to the joint span of the supports of the
feature marginals gives essential spanning. Finite-dimensional subspaces are
closed; an exceptional mark cannot enlarge this span. -/
theorem essentiallySpans_of_supports {I V : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : ∀ i, Measure (A i)} {z : ∀ i, A i → V} (mz : ∀ i, Measurable (z i))
    (full : Submodule.span ℝ (⋃ i, ((μ i).map (z i)).support) = ⊤) : EssentiallySpans μ z := by
  intro S h; apply top_unique; rw [← full, Submodule.span_le]
  refine iUnion_subset fun i ↦ support_subset_of_isClosed S.closed_of_finiteDimensional ?_
  exact (ae_map_iff (mz i).aemeasurable S.closed_of_finiteDimensional.measurableSet).mpr (h i)

/-- Finite spanning selection from a conull row property. Only *one* direction
of singleton marginal equivalence is needed, opposite to pair domination. -/
theorem exists_spanning_rows {I R V : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    [MeasurableSpace R] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : ∀ i, Measure (A i)} {σ : Measure R}
    {code : ∀ i, R → A i} {z : ∀ i, A i → V} (mc : ∀ i, Measurable (code i)) (mz : ∀ i, Measurable (z i))
    (singles : ∀ i, μ i ≪ σ.map (code i)) (spans : EssentiallySpans μ z)
    {G : R → Prop} (good : ∀ᵐ r ∂σ, G r) : ∃ rows : Finset R, (∀ r ∈ rows, G r) ∧
      Submodule.span ℝ {w | ∃ r ∈ rows, ∃ i, w = z i (code i r)} = ⊤ := by
  classical
  let W := {w | ∃ r, G r ∧ ∃ i, w = z i (code i r)}
  have full : Submodule.span ℝ W = ⊤ := by
    apply spans
    intro i; apply (singles i).ae_le
    apply (ae_map_iff (mc i).aemeasurable (((Submodule.span ℝ W).closed_of_finiteDimensional.measurableSet).preimage (mz i))).mpr
    exact good.mono fun r hr ↦ Submodule.subset_span ⟨r,hr,i,rfl⟩
  obtain ⟨w,hw,eqn⟩ := (Submodule.fg_span_iff_fg_span_finset_subset W).mp (by rw [full]; exact Module.Finite.fg_top)
  choose row hrow i hi using fun a : (w : Set V) ↦ hw a.property
  let rows := Finset.univ.image row
  refine ⟨rows,?_,?_⟩
  · intro r hr; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr; exact hrow a
  · apply top_unique
    rw [← full,eqn,Submodule.span_le]
    intro a ha; let b : (w : Set V) := ⟨a,ha⟩
    exact Submodule.subset_span ⟨row b,Finset.mem_image_of_mem _ (Finset.mem_univ _),i b,hi b⟩

/-- At a single probability law, a countable separating family of deterministic
readings makes the coefficient itself a point mass. -/
theorem dirac_of_separating {C I : Type*} [Countable I] [MeasurableSpace C] {ν : Measure C}
    [IsProbabilityMeasure ν] {read : I → C → ℝ} (sep : ∀ c d, (∀ i, read i c = read i d) → c = d)
    (fixed : ∀ i, AEConstant (read i) ν) : ∃ c, ν = dirac c := by
  choose a ha using fixed
  have H := ae_all_iff.mpr ha
  obtain ⟨c,hc⟩ := H.exists
  have he : id =ᵐ[ν] fun _ ↦ c := H.mono fun d hd ↦ sep d c (fun i ↦ (hd i).trans (hc i).symm)
  exact ⟨c,by simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using Measure.map_congr he⟩

/-- A spanning set of deterministic dot products suffices, even if the given
set is uncountable: first take a finite spanning subset, *then* combine null sets. -/
theorem dirac_of_spanning {b : ℕ} {ν : Measure (Fin b → ℝ)} [IsProbabilityMeasure ν]
    {S : Set (Fin b → ℝ)} (spans : Submodule.span ℝ S = ⊤) (fixed : ∀ z ∈ S, AEConstant (dotProduct z) ν) :
    ∃ c, ν = dirac c := by
  obtain ⟨w,hw,eqn⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp (by rw [spans]; exact Module.Finite.fg_top)
  apply dirac_of_separating (I := (w : Set (Fin b → ℝ))) (read := fun x ↦ dotProduct x.val) _ (fun i ↦ fixed _ (hw i.property))
  intro c d agree
  apply dotProduct_eq c d
  intro z
  rw [dotProduct_comm c,dotProduct_comm d]
  have hz : z ∈ Submodule.span ℝ (w : Set (Fin b → ℝ)) := by rw [← eqn,spans]; trivial
  induction hz using Submodule.span_induction with
  | mem x hx => exact agree ⟨x,hx⟩
  | zero => simp
  | add x y _ _ hx hy => simp only [add_dotProduct,hx,hy]
  | smul a x _ hx => simp only [smul_dotProduct,hx]

/-- Once fibers are known Dirac, evaluating the integral of the identity
recovers a single measurable center. This does not assume a first moment:
the total Bochner integral is used only *after* proving concentration. -/
theorem measurable_dirac_center {T C : Type*} [MeasurableSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] (K : Kernel T C)
    {ρ : Measure T} (point : ∀ᵐ q ∂ρ, ∃ c, K q = dirac c) :
    ∃ F : T → C, Measurable F ∧ ∀ᵐ q ∂ρ, K q = dirac (F q) := by
  refine ⟨fun q ↦ ∫ c, c ∂K q, stronglyMeasurable_id.integral_kernel.measurable,?_⟩
  filter_upwards [point] with q ⟨c,hc⟩; simp [hc]

end
end E101.FitLaw
