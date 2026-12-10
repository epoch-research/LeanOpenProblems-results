import Submission.AliasThin

/-! # A pure power forces critical-density free graphs at the midpoint orders

The normalized comparison is `2*c*n^(α-3/2)`. If its exponent is negative,
the binary-field subsequence contradicts convergence to zero. If it is zero,
the same subsequence bounds the constant from below. If it is positive, the
comparison already diverges. Thus in either remaining case we can thin to
the critical density at *any* orders tending to infinity.
-/

open Filter SimpleGraph Asymptotics
open scoped Classical Topology
noncomputable section
namespace Erdos713.AliasPower

private def d (n : ℕ) : ℝ :=
  2 * (extremalNumber n Alias.HFin : ℝ) / ((n : ℝ) * Real.sqrt n)

private def peak (k : ℕ) : ℕ := 2 * 4^k
private def lower (k : ℕ) : ℝ := Real.sqrt 2 * (1 - ((2 : ℝ)^k)⁻¹)

private lemma lower_le (k : ℕ) : lower k ≤ d (peak k) := by
  have hn : (0 : ℝ) < peak k := by unfold peak; positivity
  have hq : (0 : ℝ) < 2^k := by positivity
  have hsq : (4 : ℝ)^k = ((2 : ℝ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hs : Real.sqrt (peak k : ℝ) = Real.sqrt 2 * (2 : ℝ)^k := by
    simp only [peak, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hsq,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hq.le]
  have h := Alias.lower_fin k
  change peak k * 2 * (2^k - 1) ≤ 2 * extremalNumber (peak k) Alias.HFin at h
  have hb : ((peak k : ℝ) * 2 * ((2:ℝ)^k - 1)) ≤
      2 * (extremalNumber (peak k) Alias.HFin : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow k 2 (by decide)),
      Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  unfold d lower
  apply (le_div_iff₀ (mul_pos hn (Real.sqrt_pos.2 hn))).mpr
  rw [hs]
  refine le_trans (le_of_eq ?_) hb
  field_simp [hq.ne']
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private lemma lower_tendsto : Tendsto lower atTop (𝓝 (Real.sqrt 2)) := by
  have hi : Tendsto (fun k : ℕ => ((2:ℝ)^k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  change Tendsto (fun k : ℕ => Real.sqrt 2 * (1 - ((2 : ℝ)^k)⁻¹)) atTop (𝓝 (Real.sqrt 2))
  simpa only [sub_zero, mul_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hi).const_mul (Real.sqrt 2)

private lemma normalized {α c : ℝ}
    (he : IsEquivalent atTop (fun n : ℕ => (extremalNumber n Alias.HFin : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α)) :
    IsEquivalent atTop d (fun n : ℕ => (2*c) * (n : ℝ)^(α - 3/2)) := by
  let w (n : ℕ) : ℝ := 2 / ((n : ℝ) * Real.sqrt n)
  have hw := he.mul (IsEquivalent.refl (u := w))
  refine (hw.congr_left (.of_forall fun n => ?_)).congr_right ?_
  · change (extremalNumber n Alias.HFin : ℝ) * (2 / _) = 2 * _ / _
    ring
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : (n:ℝ)^(3/2:ℝ) = (n:ℝ) * Real.sqrt n := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp, Real.rpow_one, Real.sqrt_eq_rpow]
  change (c * (n:ℝ)^α) * (2/_) = (2*c) * (n:ℝ)^(α-3/2)
  rw [Real.rpow_sub hp, hs]
  ring

/-- Under the proposed power equivalence the normalized edge counts have lower
limit at least `√2`, not merely along the binary-field orders. -/
theorem lower_limit {α c : ℝ} (hc : 0 < c)
    (he : IsEquivalent atTop (fun n : ℕ => (extremalNumber n Alias.HFin : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α)) (a : ℝ) (ha : a < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop,
      a < 2 * (extremalNumber n Alias.HFin : ℝ) / ((n : ℝ) * Real.sqrt n) := by
  have h := (normalized he).symm
  have hpeak : Tendsto peak atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (4:ℕ)) (by decide)).const_mul_atTop' (by decide)
  have necessary {b : ℝ} (hb : Tendsto d atTop (𝓝 b)) : Real.sqrt 2 ≤ b :=
    le_of_tendsto_of_tendsto' lower_tendsto (hb.comp hpeak) lower_le
  change ∀ᶠ n in atTop, a < d n
  rcases lt_trichotomy (α - 3/2) 0 with hneg | hzero | hpos
  · have hp : Tendsto (fun n : ℕ => (n : ℝ)^(α - 3/2)) atTop (𝓝 0) := by
      simpa only [neg_neg, Function.comp_def] using
        (tendsto_rpow_neg_atTop (neg_pos.mpr hneg)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hd : Tendsto d atTop (𝓝 0) := h.tendsto_nhds (by simpa only [mul_zero] using hp.const_mul (2*c))
    exact False.elim ((not_le_of_gt (Real.sqrt_pos.mpr (by norm_num))) (necessary hd))
  · have hd : Tendsto d atTop (𝓝 (2*c)) := h.tendsto_nhds (by simpa only [hzero, Real.rpow_zero, mul_one] using (tendsto_const_nhds (x := 2*c) (f := (atTop : Filter ℕ))))
    exact (tendsto_order.mp hd).1 a (ha.trans_le (necessary hd))
  · have hp : Tendsto (fun n : ℕ => (n : ℝ)^(α - 3/2)) atTop atTop :=
      (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
    exact (h.tendsto_atTop (hp.const_mul_atTop (mul_pos (by norm_num) hc))).eventually (eventually_gt_atTop a)

/-- The critical sequence on the specific midway orders `4 · 4ᵏ`. -/
theorem midpoint_critical {α c : ℝ} (hc : 0 < c)
    (he : IsEquivalent atTop (fun n : ℕ => (extremalNumber n Alias.HFin : ℝ))
      (fun n : ℕ => c * (n : ℝ)^α)) :
    ∃ G : (k : ℕ) → SimpleGraph (Fin (4 * 4^k)), (∀ k, Alias.H.Free (G k)) ∧
      Tendsto (fun k => Seq.density (G k)) atTop (𝓝 (Real.sqrt 2)) := by
  have hn : Tendsto (fun k : ℕ => 4 * 4^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (4:ℕ)) (by decide)).const_mul_atTop' (by decide)
  exact AliasThin.exists_critical hn (fun a ha => hn.eventually (lower_limit hc he a ha))

end Erdos713.AliasPower
