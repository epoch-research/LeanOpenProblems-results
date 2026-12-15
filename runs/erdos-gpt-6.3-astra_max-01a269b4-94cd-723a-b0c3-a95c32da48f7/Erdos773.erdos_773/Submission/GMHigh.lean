import Submission.GMData

/-! # High angular modes in individual Gaussian residue classes -/
noncomputable section
namespace E773.GM
open Finset Filter

namespace High

private lemma emb_turn (k : ℕ) (x : ZZ) :
    emb (turn^[k] x) = Complex.I^k * emb x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have ht : emb (turn x) = Complex.I * emb x := by
      simp only [turn, emb, Int.cast_neg, mul_add, mul_left_comm Complex.I (x.2:ℂ),
        Complex.I_mul_I]
      ring
    rw [Function.iterate_succ_apply, ih, ht, pow_succ, mul_assoc]

/-- Pull the prescribed residue back through the rotation of the sector. -/
private lemma unturn {m : ℕ} (k : ℕ) (z : GU.Pair m) :
    ∃ w : GU.Pair m, ∀ x : ZZ, GU.ofInt m (turn^[k] x) = z ↔ GU.ofInt m x = w := by
  induction k generalizing z with
  | zero => exact ⟨z, fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (z.2, -z.1)
    refine ⟨w, fun x => ?_⟩
    rw [Function.iterate_succ_apply', ← hw]
    simp only [GU.ofInt, turn, Prod.ext_iff, Int.cast_neg, neg_eq_iff_eq_neg, and_comm]

/-- A rotated row either misses the class or restricts to one progression. -/
private lemma restrict_row {m : ℕ} [NeZero m] (k : ℕ) (z : GU.Pair m) (c : ℤ)
    (f : ℤ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a : ℤ, ‖∑ d ∈ (Icc (-c) (c-1)).filter (fun d => (d-a) % (m:ℤ) = 0), f d‖ ≤ B) :
    ‖∑ d ∈ Ico (-c) c, if GU.ofInt m (turn^[k] (c,d)) = z then f d else 0‖ ≤ B := by
  obtain ⟨w, hw⟩ := unturn k z
  have he (d : ℤ) : GU.ofInt m (turn^[k] (c,d)) = z ↔
      (c : ZMod m) = w.1 ∧ (d : ZMod m) = w.2 := by
    rw [hw, Prod.ext_iff]; rfl
  by_cases hc : (c : ZMod m) = w.1
  · have heq : (Ico (-c) c).filter (fun d => GU.ofInt m (turn^[k] (c,d)) = z) =
        (Icc (-c) (c-1)).filter (fun d => (d-(w.2.val:ℤ)) % (m:ℤ) = 0) := by
      ext d
      simp only [mem_filter, mem_Ico, mem_Icc, he, hc, true_and, ← Int.dvd_iff_emod_eq_zero,
        ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_eq_zero]
      rw [show d < c ↔ d ≤ c - 1 by omega]
    rw [← sum_filter, heq]
    exact h _
  · simpa only [he, hc, false_and, if_false, sum_const_zero, norm_zero] using hB

end High

/-- Uniform high-mode cancellation: the four sectors together have `4R` rows,
each with a power saving over the trivial `1/R` bound. -/
theorem highResidue [Scale] (hs : Sectors) : HighResidue := by
  intro j m inst z _hm hj
  obtain ⟨ε, he, hv⟩ := Vdc.high_row_weighted 50000
  have ht := (mild_const 16).mul_tiny (tiny_rpowH (neg_lt_zero.mpr he))
  refine ht.mono (vc_nonneg _) ?_
  to_ev
  filter_upwards [R_pos, R_grows.eventually hv, hj] with i hr hrow hi
  have hr' : 0 < (R i : ℝ) := Nat.cast_pos.mpr hr
  rw [clsSum, sum_filter, hs _ hr]
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
  calc
    _ ≤ ∑ _k ∈ range 4, ∑ _c ∈ Ico (R i:ℤ) (2*R i), 4 * (R i:ℝ)^(-1-ε) := by
      apply norm_sum_le_of_le
      intro k _
      apply norm_sum_le_of_le
      intro c hc
      obtain ⟨hl, hu⟩ := mem_Ico.mp hc
      have hcl : (R i:ℝ) ≤ c := by exact_mod_cast hl
      have hcu : (c:ℝ) ≤ 2 * R i := by exact_mod_cast hu.le
      apply High.restrict_row k (z i) c _ (by positivity)
      intro a
      have h := hrow (c:ℝ) (by linarith) hcu (j i) hi.1 hi.2
        (Complex.I^k) (by rw [norm_pow, Complex.norm_I, one_pow])
        (m i) (NeZero.pos _) a (-c) (c-1) (by omega) (by omega)
      simp only [modeTerm, atom, High.emb_turn]
      simpa only [emb, Complex.ofReal_intCast] using h
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, Nat.cast_ofNat, Int.card_Ico,
        show 2*(R i:ℤ) - R i = (R i:ℤ) by ring, Int.toNat_natCast]
      rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub hr', Real.rpow_one]
      field_simp
      ring

end E773.GM
