import Submission.E713.TorsionFinite

/-!
# Near a binary or ternary power

Use a fixed inverse error scale for affine rounding, not a rate of convergence
for the two `Small` hypotheses. No row-size window or sharp-edge assumption
is necessary for this weaker order conclusion.
-/

namespace E713
open Filter Finset SimpleGraph
noncomputable section

namespace Torsion

private lemma fixed_scale {s : ℕ} {f : ℕ → ℕ} (h : Small s f) (C : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * f n ≤ n^s := by
  have hp : 0 < (C:ℝ) := by exact_mod_cast hc
  filter_upwards [h (C:ℝ)⁻¹ (inv_pos.mpr hp)] with n hn
  have hr := mul_le_mul_of_nonneg_left hn hp.le
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hr
  exact_mod_cast hr

open Classical in
/-- The sole use of `FineDeg`: the diagonal row-pair incidence cost is
quadratically small. A single fixed exponent (`δ = 1/4`) suffices. -/
private lemma diagonal_cost {G : Hosts} (hf : FineDeg G) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (2*(G n).edgeFinset.card) ≤ n^2 := by
  classical
  have grows := ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (C:ℝ)
  filter_upwards [grows,hf (1/4) (by norm_num),eventually_gt_atTop 0] with n hC hdeg hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  change (C:ℝ) ≤ (n:ℝ)^((1:ℝ)/4) at hC
  have hv (v : Fin n) : C * (G n).degree v ≤ n := by
    have hh := mul_le_mul hC (hdeg v) (Nat.cast_nonneg _) (Real.rpow_nonneg hp.le _)
    rw [← Real.rpow_add hp] at hh
    norm_num at hh; exact_mod_cast hh
  rw [← (G n).sum_degrees_eq_twice_card_edges, mul_sum]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,sq] using
    (sum_le_sum (s := univ) fun v _ => hv v)

end Torsion

/-- The paired blocks and near-medial table force an order within one percent
of a power of two or three. This implication is independent of the extremal
construction and of upper bounds for the forbidden graph. -/
theorem powerNear {G : Hosts} {D : Tables} (hfine : FineDeg G) (hs : Sound G D)
    (ht : Small 2 (fun n => tail (G n) 4)) (hm : Small 4 (fun n => (D n).medialLoss)) :
    ∀ᶠ n : ℕ in Filter.atTop, PowerNear n := by
  classical
  let q : ℕ := 1000
  have hq : 0 < q := by decide
  filter_upwards [Torsion.fixed_scale hm ((256*q)^3) (by positivity), Torsion.fixed_scale ht 1024 (by decide),
    Torsion.diagonal_cost hfine 1024, eventually_ge_atTop (128*q)] with n hM hT hE hn
  obtain ⟨M⟩ := (D n).round_fraction hq (by simpa only [Fintype.card_fin] using hn)
    (by simpa only [Fintype.card_fin] using hM)
  have hpos : 0 < n := lt_of_lt_of_le (by positivity : 0 < 128*q) hn
  have H := Torsion.powerNear_of_model (G n) M (hs n) (by simpa only [Fintype.card_fin] using hpos)
    (Nat.mul_div_le ..) (by simpa only [Fintype.card_fin] using hT) (by simpa only [Fintype.card_fin] using hE)
  simpa only [Fintype.card_fin] using H

end
end E713
