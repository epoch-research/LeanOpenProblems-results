import Submission.Proof.Work.SecantRealSites
import Submission.Proof.Work.SecantRealFormat
import Submission.Proof.Work.RealResection

/-! # Real semialgebraic inputs for the secant argument

`Presented` is an actual real finite-sign presentation, with the indicated
coefficient field. We project the **family** `(a,x) ↦ x ∈ Y ∧ a ⬝ᵥ x = 0` by
real quantifier elimination, *then* specialize its normal. Consequently the
section tests are over the new base field, with a common format bound fixed
before the normal or the prior sites (in `uniform_section_format`, even before
the support is chosen within the prescribed format). No QE hypothesis on individual slices
is an input. All dimensions are `RealRank.dim`, as in `RealResection`.

* `clean_secant_inputs` supplies (A) in coordinates where the real span is full.
* `exists_fiber_tuple` (imported) supplies (B) over `K(p)` on the given real set.
* `dim_slice_le_of_coordinateDim` passes a resulting pointwise bound to real resection.
-/

namespace Erdos1083.SecantRealData

open RealRank SecantField SecantGenericPolar MvPolynomial RQE

noncomputable section

variable {N K : Type*} [Field K] [Algebra K ℝ]


abbrev Presented (K : Type*) [Field K] [Algebra K ℝ] (Y : Set (N → ℝ)) : Prop :=
  RQE.Semialgebraic (algebraMap K ℝ) (· ∈ Y)


theorem presented_iff_dict {Y : Set (N → ℝ)} : Presented K Y ↔
    ∃ T : Finset (MvPolynomial N K), Dict Y T := by
  constructor
  · rintro ⟨T,hT⟩
    exact ⟨T,fun x hx y hxy => (hT x y hxy).mp hx⟩
  · rintro ⟨T,hT⟩
    exact ⟨T,fun x y hxy => ⟨fun hx => hT x hx y hxy,
      fun hy => hT y hy x (fun p hp => (hxy p hp).symm)⟩⟩










variable [Fintype N] {Y : Set (N → ℝ)}

































theorem projectionDicts_of_presented (hY : Presented K Y) : ProjectionDicts K Y := by
  let g := algebraMap K ℝ
  let P (v : Empty ⊕ N → ℝ) := v ∘ Sum.inr ∈ Y
  have hP : Semialgebraic g P := hY.reindex g Sum.inr
  intro J
  apply presented_iff_dict.mp
  exact (hP.coordinateImage g ((↑) : J → N)).reindex g (Sum.elim Empty.elim id)





theorem uniform_section_dicts (hY : Presented K Y) :
    ∃ D : ℕ, ∀ (F : IntermediateField K ℝ) (a : N → F) (J : Finset N),
      ∃ T : Finset (MvPolynomial J F),
        Dict (project ((↑) : J → N) (Y ∩ hyperplane (algebraMap F ℝ ∘ a))) T ∧
        T.card ≤ D ∧ ∀ p ∈ T, p.totalDegree ≤ D := by
  classical
  obtain ⟨S,hS⟩ := hY
  let b := max S.card (S.sup totalDegree)
  have hb : HasFormat (algebraMap K ℝ) Y b := ⟨S,⟨le_max_left ..,
    fun p hp => (Finset.le_sup (f := totalDegree) hp).trans (le_max_right ..),hS⟩⟩
  obtain ⟨D,H⟩ := uniform_section_format N b
  refine ⟨D,fun F a J => ?_⟩
  obtain ⟨T,hT⟩ := H K (algebraMap K ℝ) Y hb F (algebraMap K F) (algebraMap F ℝ)
    (IsScalarTower.algebraMap_eq K F ℝ).symm a J
  exact ⟨T,fun x hx y hxy => (hT.controls x y hxy).mp hx,hT.card_le,hT.degree_le⟩


theorem projectionDicts_section (hY : Presented K Y) (F : IntermediateField K ℝ) (a : N → F) :
    ProjectionDicts F (Y ∩ hyperplane (algebraMap F ℝ ∘ a)) := by
  obtain ⟨_,H⟩ := uniform_section_dicts hY
  intro J
  obtain ⟨T,hT,_⟩ := H F a J
  exact ⟨T,hT⟩




















theorem coordinateDim_le_of_proper_section (hY : Presented K Y) {j : ℕ} (hc : LinearlyClean Y j)
    (F : IntermediateField K ℝ) (a : N → F) (hp : ¬ Y ⊆ hyperplane (algebraMap F ℝ ∘ a))
    {z : N → ℝ} (hz : z ∈ Y) (ha : z ∈ hyperplane (algebraMap F ℝ ∘ a)) :
    coordinateDim F z ≤ j - 1 :=
  (coordinateDim_le_dim (projectionDicts_section hY F a) ⟨hz,ha⟩).trans (hc _ hp)



theorem subset_hyperplane_of_full_dim (hY : Presented K Y) {j : ℕ} (hj : 0 < j) (hc : LinearlyClean Y j)
    (F : IntermediateField K ℝ) (a : N → F) {z : N → ℝ} (hz : z ∈ Y) (hr : j ≤ coordinateDim F z)
    (ha : z ∈ hyperplane (algebraMap F ℝ ∘ a)) : Y ⊆ hyperplane (algebraMap F ℝ ∘ a) := by
  by_contra hp
  have := coordinateDim_le_of_proper_section hY hc F a hp hz ha
  omega




































theorem dim_slice_le_of_coordinateDim {I : Type*} [Fintype I] [Countable K]
    (A : I × N → ℝ) (hi : AlgebraicIndependent K A) (S : Set (N → ℝ))
    {h : ℕ} (hr : ∀ z ∈ S, coordinateDim K z ≤ h) :
    dim (RealResection.slice A S) ≤ h - Fintype.card I := by
  apply RealResection.dim_slice_le_of_rank A hi S
  intro z hz
  rw [← cast_coordinateDim (K := K) z]
  exact_mod_cast hr z hz

end
end Erdos1083.SecantRealData
