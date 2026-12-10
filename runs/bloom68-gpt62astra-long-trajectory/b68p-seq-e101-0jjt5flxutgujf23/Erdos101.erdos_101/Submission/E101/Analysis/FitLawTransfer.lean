import Mathlib

/-! # Freezing pair experiments and transferring their null sets

The pair law of a designated tuple need only be absolutely continuous with
respect to the unmarked product. Neither the four designated marks nor the
four readings under a coefficient law are assumed jointly independent.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

/-- Fubini in the order needed to freeze marks *before* varying the macro root.
Joint-a.e. input even permits a predicate not known separately to be measurable. -/
theorem freeze_right {Q A : Type*} [MeasurableSpace Q] [MeasurableSpace A]
    {ρ : Measure Q} {μ : Measure A} [SFinite ρ] [SFinite μ] {P : Q → A → Prop}
    (h : ∀ᵐ u ∂ρ.prod μ, P u.1 u.2) : ∀ᵐ a ∂μ, ∀ᵐ q ∂ρ, P q a :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- In particular a designated pair intensity bounded by the Jacobian-weighted
unmarked pair intensity has the required absolute continuity. No bound on
the size of the Jacobian is needed for this implication. -/
theorem ac_of_le_weighted {B : Type*} [MeasurableSpace B] {ν μ : Measure B} {J : B → ℝ≥0∞}
    (h : ν ≤ μ.withDensity J) : ν ≪ μ :=
  h.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

variable {I : Type*} [LinearOrder I] [Countable I] {A : I → Type*} [∀ i, MeasurableSpace (A i)]

/-- Pull back the null sets of **all** distinct-port pairs to a true row law.
The transferred statement can itself be an a.e. statement about a third space. -/
theorem ae_pairs_of_domination {R : Type*} [MeasurableSpace R] {σ : Measure R}
    {code : ∀ i, R → A i} (hc : ∀ i, Measurable (code i)) {μ : ∀ i, Measure (A i)}
    (dom : ∀ i j, i < j → σ.map (fun r ↦ (code i r,code j r)) ≪ (μ i).prod (μ j))
    {P : ∀ i j, A i × A j → Prop} (good : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), P i j ab) :
    ∀ᵐ r ∂σ, ∀ i j, i < j → P i j (code i r,code j r) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ ?_
  exact ae_of_ae_map ((hc i).prodMk (hc j)).aemeasurable ((dom i j hij).ae_le (good i j hij))

/-- Simultaneous pair identities, for a.e. **fixed** true row and then a.e.
root. Domination is applied only to null sets of *marks*. -/
theorem ae_fixed_rows {R Q : Type*} [MeasurableSpace R] [MeasurableSpace Q]
    {σ : Measure R} {ρ : Measure Q} [SFinite ρ]
    {code : ∀ i, R → A i} (hc : ∀ i, Measurable (code i))
    {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)]
    (dom : ∀ i j, i < j → σ.map (fun r ↦ (code i r,code j r)) ≪ (μ i).prod (μ j))
    {P : ∀ i j, Q → A i × A j → Prop}
    (good : ∀ i j, i < j → ∀ᵐ u ∂ρ.prod ((μ i).prod (μ j)), P i j u.1 u.2) :
    ∀ᵐ r ∂σ, ∀ᵐ q ∂ρ, ∀ i j, i < j → P i j q (code i r,code j r) := by
  filter_upwards [ae_pairs_of_domination hc dom (P := fun i j ab ↦ ∀ᵐ q ∂ρ, P i j q ab)
    (fun i j hij ↦ freeze_right (good i j hij))] with r hr
  exact ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hr i j)

section Product
variable {J : Type*} [Fintype J] {B : J → Type*} [∀ j, MeasurableSpace (B j)]

/-- A pair projection of an auxiliary independent tuple has exactly the
product law, for arbitrary (possibly different) probability mark spaces. -/
theorem measurePreserving_eval_pair (ν : ∀ i, Measure (B i)) [∀ i, IsProbabilityMeasure (ν i)]
    {i j : J} (hij : i ≠ j) : MeasurePreserving (fun a : ∀ k, B k ↦ (a i, a j))
      (.pi ν) ((ν i).prod (ν j)) := by
  have hi := (iIndepFun_pi (μ := ν) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij
  have h := hi.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  change (.pi ν : Measure _).map (fun a ↦ (a i, a j)) =
    ((.pi ν : Measure _).map (Function.eval i)).prod ((.pi ν : Measure _).map (Function.eval j)) at h
  exact ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), by simpa only [(measurePreserving_eval ν _).map_eq] using h⟩

end Product

/-- Simultaneous unary and pair tests in an auxiliary product of equivalent
probability measures. The tuple is *not* sampled conditional on a true row. -/
theorem ae_good_product_tuple [Fintype I] {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {G : ∀ i, A i → Prop} {P : ∀ i j, A i × A j → Prop}
    (singles : ∀ i, ∀ᵐ a ∂μ i, G i a) (pairs : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), P i j ab) :
    ∀ᵐ a ∂Measure.pi (fun i ↦ (μ i).toFinite), (∀ i, G i (a i)) ∧ ∀ i j, i < j → P i j (a i,a j) := by
  let ν (i : I) := (μ i).toFinite
  have dom (i j : I) (h : i < j) : (.pi ν : Measure _).map (fun a ↦ (a i,a j)) ≪ (μ i).prod (μ j) := by
    rw [(measurePreserving_eval_pair ν h.ne).map_eq]
    exact (toFinite_absolutelyContinuous (μ i)).prod (toFinite_absolutelyContinuous (μ j))
  have H : ∀ᵐ a ∂Measure.pi ν, ∀ i, G i (a i) := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae (by simpa only [ν, ae_toFinite] using singles i)
  exact H.and (ae_pairs_of_domination (code := fun i ↦ Function.eval i) measurable_pi_apply dom pairs)

/-- Choose a single tuple passing all typical mark and pair tests. -/
theorem exists_good_tuple [Fintype I] {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {G : ∀ i, A i → Prop} {P : ∀ i j, A i × A j → Prop}
    (singles : ∀ i, ∀ᵐ a ∂μ i, G i a) (pairs : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), P i j ab) :
    ∃ a : ∀ i, A i, (∀ i, G i (a i)) ∧ ∀ i j, i < j → P i j (a i,a j) :=
  (ae_good_product_tuple singles pairs).exists

end
end E101.FitLaw
