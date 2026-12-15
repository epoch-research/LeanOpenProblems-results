import Submission.PairAverage
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Simultaneous Beatty primality for almost every slope. -/

noncomputable section
namespace Erdos972

open Filter Finset MeasureTheory
open scoped Topology

private lemma ae_active (B N : ℕ) :
    ∀ᵐ x : ℝ, 1 < x → x < B → x ∈ active B N := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume
    (measurable_active B N)] with x hx
  intro hx₁ hx₂
  by_contra h
  rw [Set.indicator_of_notMem h] at hx
  have ht := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hx
  rw [ENNReal.toReal_zero] at ht
  have hd : rate B / 3000 ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx₁), Ioo_mem_nhdsGT (sub_pos.mpr hx₂)]
      with r hr hr'
    have h₀ : 0 < r := hr.1
    have ha : 1 < x-r := by linarith [hr.2]
    have hb : x+r ≤ B := by linarith [hr'.2]
    change _ ≤ (_ / _ : ENNReal).toReal
    rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
      Real.volume_real_closedBall h₀.le, Real.closedBall_eq_Icc]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [active_lower ha (show x-r < x+r by linarith) hb N]
  exact (div_pos (rate_pos (show 0 < B by
    exact_mod_cast (show (0:ℝ) < B by linarith))) (by norm_num)).not_ge hd

/-- The normalized count has positive limsup for almost every slope. -/
theorem ae_intensity : ∀ᵐ x : ℝ, 1 < x →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ T : ℕ in atTop, c < intensity T x := by
  have h : ∀ᵐ x : ℝ, ∀ B N : ℕ, 1 < x → x < B → x ∈ active B N :=
    ae_all_iff.mpr fun B => ae_all_iff.mpr fun N => ae_active B N
  filter_upwards [h] with x hx
  intro hx'
  obtain ⟨B,hB⟩ := exists_nat_gt x
  refine ⟨rate B, rate_pos (by exact_mod_cast (show 0 < (B:ℝ) by linarith)),
    frequently_atTop'.mpr fun N => ?_⟩
  obtain ⟨T,hT,h⟩ := Set.mem_iUnion₂.mp (hx B N hx' hB)
  exact ⟨T,hT,h⟩

lemma prime_pairs_of_intensity {x c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ T : ℕ in atTop, c < intensity T x) :
    {p : ℕ | p.Prime ∧ Nat.Prime ⌊x*p⌋₊}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨T,hT,ht⟩ := frequently_atTop'.mp h b
  have hp : pairs T x ≠ 0 := by
    intro he
    simp [intensity, he] at ht
    exact ht.not_ge hc.le
  unfold pairs at hp
  obtain ⟨p,hp,hs⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  refine ⟨p, ⟨(mem_filter.mp h₁).2, ?_⟩, hT.trans_le h₂⟩
  by_contra he
  simp [he] at hs

/-- Almost every slope above one has infinitely many simultaneous prime pairs. -/
theorem ae_prime_pairs : ∀ᵐ x : ℝ, 1 < x →
    {p : ℕ | p.Prime ∧ Nat.Prime ⌊x*p⌋₊}.Infinite := by
  filter_upwards [ae_intensity] with x hx
  intro hx'
  obtain ⟨_,hc,h⟩ := hx hx'
  exact prime_pairs_of_intensity hc h

end Erdos972
