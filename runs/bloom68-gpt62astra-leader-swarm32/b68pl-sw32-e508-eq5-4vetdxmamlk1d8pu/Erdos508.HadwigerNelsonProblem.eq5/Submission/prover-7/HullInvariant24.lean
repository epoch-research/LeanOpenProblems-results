import Mathlib

/-! Common fixed probability measures for commuting continuous dynamics on compact spaces. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace HN
namespace HullProb
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Push-forward by a continuous self-map. -/
def push (f : C(X, X)) (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  μ.map f.continuous.measurable.aemeasurable

theorem push_cont (f : C(X,X)) : Continuous (push f) :=
  ProbabilityMeasure.continuous_map f.continuous

@[simp] theorem push_comp (f g : C(X,X)) (μ : ProbabilityMeasure X) :
    push f (push g μ) = push (f.comp g) μ := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map f.continuous.measurable g.continuous.measurable

/-- Equal-weight average of the measures indexed by 0,…,n. -/
def avg (μ : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨(((n+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range (n+1), (μ i : Measure X),
    ⟨by simp [Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel]⟩⟩

@[simp] theorem push_avg (f : C(X,X)) (μ : ℕ → ProbabilityMeasure X) (n : ℕ) :
    push f (avg μ n) = avg (fun i ↦ push f (μ i)) n := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  simp [push,ProbabilityMeasure.map,avg, Measure.map_apply f.continuous.measurable hs, Measure.smul_apply,
    Measure.finsetSum_apply]

theorem int_avg (g : X →ᵇ ℝ) (μ : ℕ → ProbabilityMeasure X) (n : ℕ) :
    ∫ x, g x ∂(avg μ n : Measure X) =
      ((n:ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), ∫ x, g x ∂(μ i : Measure X) := by
  simp only [avg, ProbabilityMeasure.coe_mk, integral_smul_measure,
    integral_finsetSum_measure (fun i _ ↦ g.integrable (μ i)), smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  simp

theorem int_avg_shift_tendsto (g : X →ᵇ ℝ) (μ : ℕ → ProbabilityMeasure X) :
    Tendsto (fun n ↦ (∫ x, g x ∂(avg (fun i ↦ μ (i+1)) n : Measure X)) -
          ∫ x, g x ∂(avg μ n : Measure X)) atTop (𝓝 0) := by
  let a (i : ℕ) : ℝ := ∫ x, g x ∂(μ i : Measure X)
  have hb (i : ℕ) : |a i| ≤ ‖g‖ := g.norm_integral_le_norm (μ i)
  have hind (n : ℕ) : _ := Finset.sum_range_sub a (n+1)
  simp only [int_avg, ← mul_sub, ← Finset.sum_sub_distrib]
  change Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), (a (i+1)-a i)) _ _
  simp_rw [hind]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ (1 / ((n:ℝ)+1)) * (-2*‖g‖))
    (h := fun n : ℕ ↦ (1 / ((n:ℝ)+1)) * (2*‖g‖))
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (-2*‖g‖)
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2*‖g‖)
  · intro n; dsimp only; rw [one_div]; gcongr
    linarith [(abs_le.mp (hb 0)).1,(abs_le.mp (hb 0)).2, (abs_le.mp (hb (n+1))).1, (abs_le.mp (hb (n+1))).2]
  · intro n; dsimp only; rw [one_div]; gcongr
    linarith [(abs_le.mp (hb 0)).1,(abs_le.mp (hb 0)).2, (abs_le.mp (hb (n+1))).1, (abs_le.mp (hb (n+1))).2]

variable [HasOuterApproxClosed X]

/-- A Cesàro-closed compact family preserved by a continuous self-map has a fixed law. -/
theorem exists_fixed {S : Set (ProbabilityMeasure X)} (hS : IsCompact S) (hne : S.Nonempty)
    (hav : ∀ (μ : ℕ → ProbabilityMeasure X), (∀ j, μ j ∈ S) → ∀ n, avg μ n ∈ S)
    (f : C(X,X)) (hf : MapsTo (push f) S S) : ∃ ν ∈ S, push f ν = ν := by
  obtain ⟨μ,hμ⟩ := hne
  let K (n : ℕ) := (push f)^[n] μ
  have hK (n : ℕ) : K n ∈ S := hf.iterate n hμ
  let V := Ultrafilter.of (atTop : Filter ℕ)
  let L := V.map (avg K)
  have hL : S ∈ L := by
    change {n | avg K n ∈ S} ∈ (V : Filter ℕ)
    exact Filter.Eventually.of_forall (hav K hK)
  obtain ⟨ν,hν,hlim₀⟩ := hS.ultrafilter_le_nhds' L hL
  have hlim : Tendsto (avg K) (V : Filter ℕ) (𝓝 ν) := by simpa [L,Tendsto] using hlim₀
  have hshift : Tendsto (fun n ↦ push f (avg K n)) (V : Filter ℕ) (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have hd := (int_avg_shift_tendsto g K).mono_left (Ultrafilter.of_le _)
    have h0 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
    have hrec (j : ℕ) : push f (K j) = K (j+1) := by simp [K, Function.iterate_succ_apply']
    simp only [push_avg, hrec]
    simpa using hd.add h0
  exact ⟨ν,hν,tendsto_nhds_unique ((push_cont f).continuousAt.tendsto.comp hlim) hshift⟩

def fixSet (f : C(X,X)) : Set (ProbabilityMeasure X) := {μ | push f μ = μ}

lemma closed_fixSet (f : C(X,X)) : IsClosed (fixSet f) :=
  isClosed_eq (push_cont f) continuous_id

omit [HasOuterApproxClosed X] in
lemma avgFix (f : C(X,X)) (μ : ℕ → ProbabilityMeasure X) (h : ∀ n, μ n ∈ fixSet f) (n : ℕ) :
    avg μ n ∈ fixSet f := by
  change ∀ n, push f (μ n) = μ n at h
  change push f (avg μ n) = avg μ n
  simp [h]

/-- Markov–Kakutani for the push-forwards of an arbitrary family of commuting maps.
The initial family of laws can impose other symmetries normalized by these maps. -/
theorem exists_common_fixed [T2Space X] [CompactSpace X] {S : Set (ProbabilityMeasure X)} (hS : IsClosed S) (hne : S.Nonempty)
    (hav : ∀ (μ : ℕ → ProbabilityMeasure X), (∀ j, μ j ∈ S) → ∀ n, avg μ n ∈ S)
    {I : Type*} (F : I → C(X,X)) (hF : ∀ i, MapsTo (push (F i)) S S)
    (hcomm : ∀ i j, (F i).comp (F j) = (F j).comp (F i)) :
    ∃ ν ∈ S, ∀ i, push (F i) ν = ν := by
  classical
  let Q (i : I) := fixSet (F i)
  have hc (i : I) : IsClosed (Q i) := closed_fixSet _
  suffices h : (S ∩ ⋂ i, Q i).Nonempty by
    rcases h with ⟨μ,hSμ,hQμ⟩
    exact ⟨μ,hSμ,fun i ↦ (mem_iInter.mp hQμ i : μ ∈ Q i)⟩
  apply hS.isCompact.inter_iInter_nonempty Q hc
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hne
  | @insert i s hi ih =>
    let K := S ∩ ⋂ j ∈ s, Q j
    have hK : IsClosed K := hS.inter (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ hc j)
    have memK μ : μ ∈ K ↔ μ ∈ S ∧ ∀ j ∈ s, push (F j) μ = μ := by simp [K,Q,fixSet]
    have havK (μ : ℕ → ProbabilityMeasure X) (hμ : ∀ n, μ n ∈ K) (n : ℕ) : avg μ n ∈ K := by
      apply (memK _).mpr
      refine ⟨hav μ (fun j ↦ ((memK _).mp (hμ j)).1) n, fun j hj ↦ ?_⟩
      exact avgFix (F j) μ (fun m ↦ ((memK _).mp (hμ m)).2 j hj) n
    have hFK : MapsTo (push (F i)) K K := by
      intro μ hμ
      obtain ⟨hμ,hj⟩ := (memK _).mp hμ
      apply (memK _).mpr
      refine ⟨hF i hμ, fun j hjs ↦ ?_⟩
      rw [push_comp, hcomm, ← push_comp, hj j hjs]
    obtain ⟨ν, hν, hiν⟩ := exists_fixed hK.isCompact ih havK (F i) hFK
    obtain ⟨hν,hjs⟩ := (memK _).mp hν
    refine ⟨ν,hν,mem_iInter₂.mpr (fun j hj ↦ ?_)⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs'
    · exact hiν
    · exact hjs _ hjs'

end HullProb
end HN
