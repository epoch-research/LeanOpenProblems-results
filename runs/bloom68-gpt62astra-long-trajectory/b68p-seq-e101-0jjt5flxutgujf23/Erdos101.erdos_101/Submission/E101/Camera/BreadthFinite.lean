import Submission.E101.Camera.BreadthExit

/-! # Finite-list versions of moving breadth and real incidence tests

The root may be required to pass density, name width and *all* adaptive
plane tests on the same crop. The probability loss is paid by a union bound,
not by independence. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Function Filter
open scoped Classical ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m d : ℕ} (M : Model k m μ gap X)

omit [Countable k] in
/-- In a full chart, the existential rank ceiling is exactly the maximum
over **hyperplanes**. Smaller flats do not constitute an extra bad event. -/
theorem heavy_iff_covector (hm : 0 < m) (z : Ω) (J : Finset Role) (W L : ℝ) : z ∈ Heavy M J W L (m-1) ↔
    ∃ f : V k m →ₗ[k] k, f ≠ 0 ∧ ∃ U : Finset Flag, L ≤ (U.card:ℝ) ∧
    ∀ i ∈ U, isRep (X z) i ∧ |(X z).off i| < W ∧ i.2 ∈ J ∧ f (M.q z i) = 0 := by
  constructor
  · rintro ⟨⟨S,U⟩,⟨dim,h⟩,hL⟩
    have lt : S < ⊤ := lt_top_iff_ne_top.mpr (fun e => by change finrank k S ≤ m-1 at dim; rw [e,finrank_top,finrank_fin_fun] at dim; omega)
    obtain ⟨f,hf,hS⟩ := S.exists_le_ker_of_lt_top lt
    exact ⟨f,hf,U,hL,fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1,LinearMap.mem_ker.mp (hS (h i hi).2.2.2)⟩⟩
  · rintro ⟨f,hf,U,hL,h⟩; refine ⟨(LinearMap.ker f,U),⟨?_,fun i hi => ⟨(h i hi).1,(h i hi).2.1,(h i hi).2.2.1,(h i hi).2.2.2⟩⟩,hL⟩
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hf; rw [finrank_fin_fun] at dim; dsimp; omega

omit [Countable k] in
/-- Equivalent input from arbitrary finite distinct occurrences. They need
not be canonical or locally enumerated; duplicates by name are forbidden. -/
theorem heavy_iff_occurrences (J : Finset Role) (W L : ℝ) (hg : 0 < gap) : ∀ᵐ z ∂μ,
    z ∈ Heavy M J W L d ↔ ∃ S : Flat k m, finrank k S ≤ d ∧ ∃ U : Finset Flag, L ≤ (U.card:ℝ) ∧
    FinsetWitness (X z) W U ∧ ∀ i ∈ U, i.2 ∈ J ∧ M.q z i ∈ S := by
  filter_upwards [M.drawing.valid,M.names] with z v named; constructor
  · rintro ⟨⟨S,U⟩,⟨dim,h⟩,hL⟩
    refine ⟨S,dim,U,hL,⟨fun i hi => ⟨(h i hi).1.1,(h i hi).2.1⟩,fun {i} hi {j} hj ne => Bool.eq_false_iff.mpr
      fun same => ne (v.nameLaw.eq_of_isRep_same (h i hi).1 (h j hj).1 same)⟩,fun i hi => (h i hi).2.2⟩
  · rintro ⟨S,hS,U,hL,w,all⟩; refine ⟨(S,U.image (repOf (X z))),⟨hS,?_⟩,?_⟩
    · intro i hi; obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨live,inside⟩ := w.1 j hj; have e := v.nameLaw.same_repOf live
      exact ⟨v.nameLaw.isRep_repOf live,(v.same_data e).2.2.2 ▸ inside,v.role_of_same hg e ▸ (all j hj).1,
        (ray_mem_iff ((named j _ live (v.same_data e).2.1).2 e) S).mp (all j hj).2⟩
    · dsimp; rwa [card_image_of_injOn (w.injOn_repOf v.nameLaw)]

variable [IsProbabilityMeasure μ] [MeasurableConstVAdd Cell Ω]

omit [Countable k] in
/-- Along *all* sufficiently large scales, a probability bounded away from
zero of a positive true square with linear witness budget and the requested
uniform strip bound (the latter also tests names not witnessed in the crop).
Density, width and passing-probability constants precede both strip tests. -/
theorem Broad.finite_crops (hb : Broad M d) (hg : 0 < gap) :
    ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∃ η > (0:ℝ), ∀ A ε : ℝ, 0 < A → 0 < ε → ∀ᶠ n : ℕ in atTop,
    η ≤ μ.real {z | z ∉ Heavy M univ (A*n) (ε*n) d ∧ ∃ P : Finset Cell, P ⊆ Core.liveRows n (X z) ∧
      δ*n^2 ≤ (P.card:ℝ) ∧ ((Core.names (Core.table n (X z)) P).card:ℝ) ≤ B*n} := by
  obtain ⟨Q⟩ := Core.exists_source M.drawing hg
  let ρ := ∫ z, liveAtZero (X z) ∂μ; have pos : 0 < ρ := M.drawing.active
  refine ⟨ρ,pos,Q.B,Q.B_pos,ρ/8,by positivity,fun A ε hA hε => ?_⟩
  filter_upwards [Q.expected,hb A ε (ρ/8) hA hε (by positivity),eventually_ge_atTop 1] with n exp small hn
  let good := {z | ρ*(n:ℝ)^2 ≤ ((Q.cells n z).card:ℝ)}
  have mg : MeasurableSet good := measurableSet_le measurable_const ((measurable_of_countable (fun u : Finset Cell => (u.card:ℝ))).comp (Q.measurable_cells n))
  have hi := Core.integrable_card (μ := μ) (Q.measurable_cells n) (fun z => card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..)))
  have dom z : ((Q.cells n z).card:ℝ) ≤ ρ*n^2 + good.indicator (fun _ => 4*(n:ℝ)^2) z := by
    by_cases hz : z ∈ good
    · rw [Set.indicator_of_mem hz]; have bd := card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..)); rw [Core.card_square] at bd
      have : ((Q.cells n z).card:ℝ) ≤ (2*n)^2 := by exact_mod_cast bd
      nlinarith [mul_nonneg pos.le (sq_nonneg (n:ℝ))]
    · rw [Set.indicator_of_notMem hz,add_zero]; exact le_of_not_ge hz
  have bnd := integral_mono hi ((integrable_const _).add ((integrable_const _).indicator mg)) dom
  change (∫ z, ((Q.cells n z).card:ℝ) ∂μ) ≤ ∫ z, ρ*(n:ℝ)^2 + good.indicator (fun _ => 4*(n:ℝ)^2) z ∂μ at bnd
  rw [integral_add (integrable_const _) ((integrable_const (4*(n:ℝ)^2)).indicator mg),integral_const,
    probReal_univ,one_smul,integral_indicator_const _ mg,smul_eq_mul] at bnd
  have pg : ρ/4 ≤ μ.real good := by
    have p : 0 < (n:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hn) _
    apply le_of_mul_le_mul_right (a := (n:ℝ)^2) _ p
    change 2*ρ*(n:ℝ)^2 ≤ _ at exp
    nlinarith only [exp,bnd]
  let E := Heavy M univ (A*n) (ε*n) d
  have union : good ⊆ (good \ E) ∪ E := by intro z hz; by_cases h : z ∈ E <;> simp [hz,h]
  have lower := (measureReal_mono (μ := μ) union).trans (measureReal_union_le _ _)
  apply le_trans (b := μ.real (good \ E)) (by change μ.real E < ρ/8 at small; linarith)
  apply measureReal_mono _ (measure_ne_top _ _); intro z ⟨h,hE⟩; exact ⟨hE,_,Q.sub_liveRows n z,h,Q.width n z⟩

end
end E101.Camera.Breadth
