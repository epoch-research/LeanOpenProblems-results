import Submission.Proof.Owners128Dense
import Submission.Proof.Focus127Sizes

/-! # Launching the first rerun

Two elementary interfaces: a positive prime-density cohort pays a fixed sparse
loss, and any finite collection of eventual estimates can be imposed on an
actual full counterexample square *before* choosing its word-dependent masks. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126 Focus127
open scoped Topology
noncomputable section

/-- The first, `dP/L`-sized, cohort meets the sparse input condition with
`c=1` for every sufficiently large scale (uniformly in `P` and `O`). -/
theorem dense_to_sparse {d : ℝ} (hd : 0<d) : ∀ᶠ L : ℝ in atTop,
    ∀ (P : ℕ) (O : Finset ℕ), d*P/L ≤ O.card → (P:ℝ)*exp (-scaleLoss L) ≤ O.card := by
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop d⁻¹] with L hL inv
  have lp : 0<L := by linarith only [hL]
  have root : 2 ≤ sqrt L := (Real.le_sqrt (by norm_num : (0:ℝ)≤2) lp.le).mpr (by nlinarith only [hL])
  have price : 2*log L ≤ scaleLoss L := mul_le_mul_of_nonneg_right root (log_nonneg (by linarith only [hL]))
  have bd := exp_le_exp.mpr (neg_le_neg price)
  rw [show -(2*log L) = -(log L + log L) by ring,exp_neg (log L+log L),exp_add,exp_log lp] at bd
  have one : 1≤d*L := by
    have hh := (div_le_iff₀ hd).mp (show 1/d≤L by simpa using inv)
    simpa only [mul_comm L] using hh
  intro P O mass; apply le_trans _ mass
  calc (P:ℝ)*exp (-scaleLoss L) ≤ P*(L*L)⁻¹ := mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg _)
       _ ≤ d*P/L := by
         rw [←div_eq_mul_inv, div_le_div_iff₀ (mul_pos lp lp) lp]
         nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α:=ℝ) P)) lp.le]

/-- Useful when `H` includes several runs at different fixed parameters. -/
theorem exists_full_with (hneg : ¬ (Erdos970.Research.QuadraticBound)) {H : ℕ → Prop}
    (h : ∀ᶠ x : ℕ in atTop, H x) (B : ℕ) : ∃ x ≥ B, H x ∧ ∃ n a, Full x n a := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  obtain ⟨x,hx,word⟩ := exists_full hneg (max B b)
  exact ⟨x,(le_max_left ..).trans hx,hb _ ((le_max_right ..).trans hx),word⟩

/-- The raw power band itself has fixed positive mass; callers need not
assume that the initial .46--.48 (or any other compact) band is nonempty. -/
theorem band_supply {v w : ℝ} (hv : 0<v) (hvw : v<w) :
    0 < log (w/v)/2 ∧ ∀ᶠ x : ℕ in atTop, log (w/v)/2 ≤ recip (band ((x^2:ℕ):ℝ) v w) := by
  have pos := half_pos (log_pos ((one_lt_div hv).mpr hvw))
  refine ⟨pos,?_⟩
  filter_upwards [square_tendsto.eventually (band_margin hv hvw.le pos)] with x h
  linarith only [(abs_le.mp h).1]

end
end Erdos970.Research.Owners128
