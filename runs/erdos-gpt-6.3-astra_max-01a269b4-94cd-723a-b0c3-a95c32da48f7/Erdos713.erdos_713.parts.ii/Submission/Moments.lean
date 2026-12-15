import Submission.Power

open SimpleGraph Filter Asymptotics Finset Topology

namespace Erdos713

/-- Sum the tangent bound for `t ↦ t^(α/2)` at `1`, with `t = (u i / M)^2`.
This formulation does not require a nonempty index type or normalized weights. -/
private lemma sum_rpow_of_second_moment {I : Type*} {α M : ℝ}
    (hα : α ∈ Set.Ico 1 2) (T : Finset I) (w : I → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (u : I → ℕ) (hM : 0 < M)
    (hu : (∑ i ∈ T, w i * (u i : ℝ)^2) ≤ (∑ i ∈ T, w i) * (M^2 + 2*M)) :
    (∑ i ∈ T, w i * (u i : ℝ)^α) ≤ (∑ i ∈ T, w i) * (1 + 2/M) * M^α := by
  have ha₀ : 0 ≤ α / 2 := by linarith [hα.1]
  have ha₁ : α / 2 ≤ 1 := by linarith [hα.2]
  have ht (x : ℝ) (hx : 0 ≤ x) :
      x^α / M^α ≤ 1 + α / 2 * (x^2 / M^2 - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := (x / M)^2 - 1)
      (by linarith [sq_nonneg (x / M)]) ha₀ ha₁
    rwa [show 1 + ((x / M)^2 - 1) = (x / M)^2 by ring,
      ← Real.rpow_natCast_mul (div_nonneg hx hM.le),
      show ((2 : ℕ) : ℝ) * (α / 2) = α by norm_num; ring,
      Real.div_rpow hx hM.le, div_pow] at h
  have hs : (∑ i ∈ T, w i * (u i : ℝ)^2 / M^2) - (∑ i ∈ T, w i) ≤
      (∑ i ∈ T, w i) * (2 / M) := by
    rw [← sum_div, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < M^2)]
    refine hu.trans_eq ?_
    field_simp
    ring
  have hw' := sum_nonneg hw
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hM α), sum_div]
  calc
    _ ≤ ∑ i ∈ T, (w i + α / 2 * (w i * (u i : ℝ)^2 / M^2 - w i)) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (ht (u i) (by positivity)) (hw i hi)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, mul_add _ 1, mul_one]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs ha₀).trans
        (mul_le_of_le_one_left (by positivity) ha₁))

/-- A power law for the extremal number gives a uniform bound in terms of the
second moment of the orders, with an additive constant for small orders. -/
lemma weighted_ex_from_moment {q : ℕ} {H : SimpleGraph (Fin q)} {α c C : ℝ}
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (hC : c < C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {I : Type*} (T : Finset I) (w : I → ℝ), (∀ i ∈ T, 0 ≤ w i) →
      ∀ (u : I → ℕ) (M : ℝ), 0 < M →
      (∑ i ∈ T, w i * (u i : ℝ)^2) ≤ (∑ i ∈ T, w i) * (M^2 + 2*M) →
      (∑ i ∈ T, w i * (extremalNumber (u i) H : ℝ)) ≤
        (∑ i ∈ T, w i) * (A + C * M^α * (1 + 2/M)) := by
  have hC₀ : 0 < C := hc.trans hC
  have htail : ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤ C * (n : ℝ)^α := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_normalize hc hf).eventually_lt_const hC]
      with n hn h
    exact ((div_lt_iff₀ (by positivity : 0 < (n : ℝ)^α)).mp h).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  let A := ∑ n ∈ range N, (extremalNumber n H : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hbound (n : ℕ) : (extremalNumber n H : ℝ) ≤ A + C * (n : ℝ)^α := by
    rcases lt_or_ge n N with hn | hn
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact single_le_sum (f := fun k => (extremalNumber k H : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr hn)
    · exact le_add_of_nonneg_of_le hA (hN n hn)
  refine ⟨A, hA, ?_⟩
  intro I T w hw u M hM hu
  calc
    _ ≤ ∑ i ∈ T, (w i * A + C * (w i * (u i : ℝ)^α)) := by
      refine sum_le_sum fun i hi => ?_
      exact (mul_le_mul_of_nonneg_left (hbound (u i)) (hw i hi)).trans_eq (by ring)
    _ = (∑ i ∈ T, w i) * A + C * (∑ i ∈ T, w i * (u i : ℝ)^α) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    _ ≤ (∑ i ∈ T, w i) * A + C * ((∑ i ∈ T, w i) * (1 + 2/M) * M^α) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_rpow_of_second_moment hα T w hw u hM hu) hC₀.le)
    _ = _ := by ring

/-- Above a fixed scale the moment bound can use any coefficient strictly
larger than the asymptotic leading coefficient. -/
lemma sharp_ex_from_moment {q : ℕ} {H : SimpleGraph (Fin q)} {α c C : ℝ}
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (h : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ) ^ α))
    (hC : c < C) :
    ∃ K : ℝ, ∀ {I : Type*} (T : Finset I) (w : I → ℝ), (∀ i ∈ T, 0 ≤ w i) →
      ∀ (u : I → ℕ) (M : ℝ), K ≤ M →
      (∑ i ∈ T, w i * (u i : ℝ)^2) ≤ (∑ i ∈ T, w i) * (M^2 + 2*M) →
      (∑ i ∈ T, w i * (extremalNumber (u i) H : ℝ)) ≤ (∑ i ∈ T, w i) * (C * M^α) := by
  obtain ⟨C', hc', hC'⟩ := exists_between hC
  obtain ⟨A, hA, ha⟩ := weighted_ex_from_moment hα hc h hc'
  have hp := tendsto_rpow_atTop (show 0 < α from zero_lt_one.trans_le hα.1)
  have ht : Tendsto (fun M : ℝ => A / M^α + C' * (1 + 2/M)) atTop (𝓝 C') := by
    have ht := (tendsto_const_nhds (x := A)).div_atTop hp |>.add
      ((tendsto_const_nhds (x := C')).mul ((tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_const_nhds.div_atTop (a := (2:ℝ)) tendsto_id)))
    simpa using ht
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((ht.eventually_lt_const hC').and (eventually_gt_atTop 0))
  refine ⟨K, ?_⟩
  intro I T w hw u M hm hu
  obtain ⟨hk,hM⟩ := hK M hm
  refine (ha T w hw u M hM hu).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg hw))
  calc
    _ = (A / M^α + C' * (1 + 2/M)) * M^α := by
      rw [add_mul, div_mul_cancel₀ _ (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk.le (by positivity)

end Erdos713
