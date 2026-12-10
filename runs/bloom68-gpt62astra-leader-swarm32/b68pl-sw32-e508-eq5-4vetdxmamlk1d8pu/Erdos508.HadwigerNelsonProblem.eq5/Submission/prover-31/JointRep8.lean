import Mathlib

/-! # Jointly measurable representatives of continuous `L²`-valued families -/

open Filter Set MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace HN

/-- A continuous `L²`-valued family on a separable space has a jointly measurable
representative agreeing a.e. at **every** parameter, not just at almost all parameters. -/
theorem jointRep {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeparableSpace X] [Nonempty X]
    (f : X → Lp ℝ 2 μ) (hf : Continuous f) :
    ∃ F : X × Ω → ℝ, Measurable F ∧ ∀ x, (fun ω => F (x, ω)) =ᵐ[μ] ⇑(f x) := by
  classical
  let z := denseSeq X
  let eps (n : ℕ) : ℝ := (1/2)^n
  have he (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have ex (n : ℕ) (x : X) : ∃ j, dist (f (z j)) (f x) < eps n := by
    apply (denseRange_denseSeq X).exists_mem_open (s := {y | dist (f y) (f x) < eps n})
    · exact isOpen_lt (hf.dist continuous_const) continuous_const
    · exact ⟨x, by simpa using he n⟩
  let idx n x := Nat.find (ex n x)
  have hm (n : ℕ) : Measurable (idx n) := by
    apply measurable_find (ex n)
    intro k
    exact (isOpen_lt (continuous_const.dist hf) continuous_const).measurableSet
  let G (n : ℕ) (a : X × Ω) : ℝ := f (z (idx n a.1)) a.2
  have hmG (n : ℕ) : Measurable (G n) := by
    let Z : ℕ × Ω → ℝ := fun a => f (z a.1) a.2
    have hZ : Measurable Z := measurable_from_prod_countable_right
      (fun j => (Lp.stronglyMeasurable (f (z j))).measurable)
    exact hZ.comp (((hm n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨_, Measurable.limsup hmG, fun x => ?_⟩
  let h (n : ℕ) : Lp ℝ 2 μ := f (z (idx n x)) - f x
  have hs : Summable (fun n => ‖h n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (g := fun n => ‖h n‖) (f := eps)
    · intro n
      simpa [h, idx, ←dist_eq_norm] using (Nat.find_spec (ex n x)).le
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have H : ∀ᵐ ω ∂μ, Summable (fun n => ‖h n ω‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
      (fun n => Lp.aestronglyMeasurable (h n))
    simpa only [←Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr hs
  have hsub : ∀ᵐ ω ∂μ, ∀ n, h n ω = G n (x,ω) - f x ω :=
    ae_all_iff.2 fun n => Lp.coeFn_sub _ _
  filter_upwards [H,hsub] with ω hw heq
  apply Tendsto.limsup_eq
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [←heq] using hw.tendsto_atTop_zero

end HN
