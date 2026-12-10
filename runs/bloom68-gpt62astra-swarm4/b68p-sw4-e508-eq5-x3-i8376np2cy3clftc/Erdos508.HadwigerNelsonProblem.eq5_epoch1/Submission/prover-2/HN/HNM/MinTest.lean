import Submission.HN.HNM.MinProfile

/-! # Testing weakly convergent bounded profiles

A weak `L²(weight)` limit can be tested against any `L¹` function for any sigma-finite
measure absolutely continuous with respect to area. Truncate the test and use the
pointwise unit bound on differences for a uniform estimate of the tail.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace HNM.Profiles
noncomputable section

def delta (a b : Coord) (x : ℂ) : ℝ := a.field x - b.field x

theorem delta_meas (a b : Coord) : Measurable (delta a b) := a.field_meas.sub b.field_meas

theorem norm_delta (a b : Coord) (x : ℂ) : ‖delta a b x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le, delta]
  constructor <;> linarith [a.field_nonneg x, a.field_le x, b.field_nonneg x, b.field_le x]

private theorem test₂ {α : Type*} {l : Filter α} {a : α → Coord} {b : Coord} (ha : Tendsto a l (𝓝 b))
    {h : ℂ → ℝ} (hh : MemLp h 2 weight) :
    Tendsto (fun n => ∫ x, h x * delta (a n) b x ∂weight) l (𝓝 0) := by
  let v : Hilb := hh.toLp h
  have eval (c : Coord) : c.1 v = ∫ x, h x * c.field x ∂weight := by
    rw [← repr_eval, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [c.field_ae, hh.coeFn_toLp] with x hc hx
    simp [v, hx, hc]
  have int (c : Coord) := (hh.integrable (by norm_num)).mul_bdd c.field_meas.aestronglyMeasurable
    (.of_forall c.norm_field)
  have hlim := (((WeakDual.eval_continuous v).comp continuous_subtype_val).tendsto b).comp ha
  have hsub := hlim.sub (tendsto_const_nhds (x := b.1 v))
  simpa only [Function.comp_apply, delta, mul_sub, integral_sub (int _) (int _), ← eval, sub_self] using hsub

theorem tendsto_test_weight {α : Type*} {l : Filter α} {a : α → Coord} {b : Coord} (ha : Tendsto a l (𝓝 b))
    {h : ℂ → ℝ} (hm : Measurable h) (hi : Integrable h weight) :
    Tendsto (fun n => ∫ x, h x * delta (a n) b x ∂weight) l (𝓝 0) := by
  let T (j : ℕ) := {x : ℂ | (j : ℝ) < ‖h x‖}
  have mt (j) : MeasurableSet (T j) := measurableSet_lt measurable_const hm.norm
  have anti : Antitone T := by
    intro i j hij x hx
    exact lt_of_le_of_lt (Nat.cast_le (α := ℝ) |>.2 hij) (show (j : ℝ) < ‖h x‖ from hx)
  have empty : (⋂ j, T j) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖h x‖
    exact hn.not_ge (le_of_lt (mem_iInter.1 hx n))
  have tail : Tendsto (fun j => ∫ x in T j, ‖h x‖ ∂weight) atTop (𝓝 0) := by
    simpa [empty] using anti.tendsto_setIntegral mt (hi.norm.integrableOn (s := T 0))
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j, hj⟩ := (tail.eventually_lt_const (half_pos hε)).exists
  let t := (T j)ᶜ
  have ht : MeasurableSet t := (mt j).compl
  have h₂ : MemLp (t.indicator h) 2 weight := by
    apply MemLp.of_bound ((hm.indicator ht).aestronglyMeasurable) (j : ℝ)
    filter_upwards with x
    by_cases hx : x ∈ t
    · rw [indicator_of_mem hx]; exact not_lt.1 hx
    · simp [hx]
  have on_t : Tendsto (fun n => ∫ x in t, h x * delta (a n) b x ∂weight) l (𝓝 0) := by
    simpa only [← indicator_mul_left, integral_indicator ht] using test₂ ha h₂
  filter_upwards [Metric.tendsto_nhds.1 on_t (ε/2) (half_pos hε)] with n hn
  have hnorm (x) : ‖h x * delta (a n) b x‖ ≤ ‖h x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_delta _ _ _)
  have htol := norm_integral_le_of_norm_le (hi.norm.integrableOn (s := T j)) (.of_forall hnorm)
  have hi' := hi.mul_bdd (delta_meas (a n) b).aestronglyMeasurable (.of_forall (norm_delta _ _))
  rw [dist_zero_right] at hn ⊢
  rw [← integral_add_compl ht hi']
  exact (norm_add_le _ _).trans_lt (by simpa [t] using add_lt_add hn (htol.trans_lt hj))

/-- Radon–Nikodym transfer to an arbitrary absolutely continuous test measure, not just area. -/
theorem tendsto_test {α : Type*} {l : Filter α} {a : α → Coord} {b : Coord} (ha : Tendsto a l (𝓝 b))
    {ν : Measure ℂ} [SigmaFinite ν] (hac : ν ≪ volume) {h : ℂ → ℝ} (hi : Integrable h ν) :
    Tendsto (fun n => ∫ x, h x * delta (a n) b x ∂ν) l (𝓝 0) := by
  have hν := hac.trans (absolutelyContinuous_toFinite volume)
  let h' := hi.1.mk h
  have hm : Measurable h' := hi.1.stronglyMeasurable_mk.measurable
  have hi' : Integrable h' ν := hi.congr hi.1.ae_eq_mk
  have hlim := tendsto_test_weight ha ((Measure.measurable_rnDeriv ν weight).ennreal_toReal.mul hm)
    ((integrable_toReal_rnDeriv_mul_iff hν).2 hi')
  refine hlim.congr' (.of_forall fun n => ?_)
  simp only [Pi.mul_apply, mul_assoc, integral_toReal_rnDeriv_mul hν]
  apply integral_congr_ae
  filter_upwards [hi.1.ae_eq_mk] with x hx using congrArg (· * delta (a n) b x) hx.symm

end
end HNM.Profiles
