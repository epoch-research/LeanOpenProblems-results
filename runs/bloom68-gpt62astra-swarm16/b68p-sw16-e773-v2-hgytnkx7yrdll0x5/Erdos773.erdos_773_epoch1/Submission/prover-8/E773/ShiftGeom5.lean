import Submission.E773.Base

/-!
# Shifted geometric sums on a complete frequency grid

On an integer interval of length `L`, the trivial bound for one geometric sum is `L`.
Use it for the (at most one) grid frequency strictly closer than `1/(2Q)` to an
integer. At every other frequency the geometric-series identity and the chord bound
give `Q`. This works also for a shift at a midpoint, resonance, or `L = 0`.
-/

noncomputable section
namespace E773.ShiftGeom5
open Finset
open scoped ComplexConjugate

private lemma e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp [e, mul_add, add_mul, Complex.exp_add]

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  rw [e, ← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1; push_cast; ring

private lemma e_mul_nat (t : ℝ) (n : ℕ) : e (t * n) = e t ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma e_neg (t : ℝ) : e (-t) = conj (e t) := by
  rw [e, e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

/-- The unnormalized interval kernel; the variable of summation is signed. -/
def intervalSum (a : ℤ) (L : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ Ico a (a + (L : ℤ)), e (t * (x : ℝ))

theorem intervalSum_add_intCast (a : ℤ) (L : ℕ) (t : ℝ) (k : ℤ) :
    intervalSum a L (t + k) = intervalSum a L t := by
  simp only [intervalSum, add_mul, ← Int.cast_mul, e_add, e_int, mul_one]

theorem intervalSum_periodic (a : ℤ) (L : ℕ) : Function.Periodic (intervalSum a L) 1 :=
  fun t => by simpa only [Int.cast_one] using intervalSum_add_intCast a L t 1

theorem intervalSum_neg (a : ℤ) (L : ℕ) (t : ℝ) :
    intervalSum a L (-t) = conj (intervalSum a L t) := by
  simp only [intervalSum, neg_mul, e_neg, map_sum]

theorem norm_intervalSum_le_length (a : ℤ) (L : ℕ) (t : ℝ) :
    ‖intervalSum a L t‖ ≤ (L : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [e_norm, Int.card_Ico]

/-- Jordan's inequality on the representative within half a turn of zero. -/
private theorem chord (t : ℝ) : 4 * |t - (round t : ℝ)| ≤ ‖1 - e t‖ := by
  let u := t - (round t : ℝ)
  have eu : e u = e t := by
    dsimp only [u]; rw [sub_eq_add_neg, ← Int.cast_neg, e_add, e_int, mul_one]
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hx : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hx
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  change 4 * |u| ≤ _
  rw [← eu, norm_sub_rev, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  linarith only [hs]

/-- Division-free estimate: valid even if the frequency is integral or the interval empty. -/
theorem norm_intervalSum_mul_dist_le (a : ℤ) (L : ℕ) (t : ℝ) :
    ‖intervalSum a L t‖ * (2 * |t - (round t : ℝ)|) ≤ 1 := by
  have geom : intervalSum a L t = e (t * a) * ∑ n ∈ range L, e t ^ n := by
    simp only [intervalSum, Int.Ico_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast,
      sum_map, Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply,
      Int.cast_add, Int.cast_natCast, mul_add, e_add, e_mul_nat, Finset.mul_sum]
  have h : ‖intervalSum a L t‖ * ‖1 - e t‖ ≤ 2 := by
    rw [← norm_mul, geom, mul_assoc, geom_sum_mul_neg, norm_mul, e_norm, one_mul]
    simpa only [norm_one, norm_pow, e_norm, one_pow, one_add_one_eq_two] using
      norm_sub_le (1 : ℂ) (e t ^ L)
  nlinarith only [(mul_le_mul_of_nonneg_left (chord t) (norm_nonneg (intervalSum a L t))).trans h]

/-- A strict near-hit determines the residue: rescaling puts `-θQ` within half a
unit of the integer `r - Q * round (θ + r/Q)`. Reduce that integer modulo `Q`. -/
private lemma near_residue {Q : ℕ} (hQ : 0 < Q) (θ : ℝ) (r : Fin Q)
    (h : |θ + (r.val : ℝ) / Q - (round (θ + (r.val : ℝ) / Q) : ℝ)| * Q < 1 / 2) :
    round (-θ * Q) % (Q : ℤ) = (r.val : ℤ) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let t := θ + (r.val : ℝ) / Q
  let z : ℤ := (r.val : ℤ) - round t * (Q : ℤ)
  have he : (z : ℝ) - (-θ * Q) = (t - (round t : ℝ)) * Q := by
    dsimp only [z]; push_cast
    rw [sub_mul, show t * Q = θ * Q + r.val by
      dsimp only [t]; rw [add_mul, div_mul_cancel₀ _ hq.ne']]
    ring
  have hz : |(z : ℝ) - (-θ * Q)| < 1 / 2 := by
    rwa [he, abs_mul, abs_of_pos hq]
  have hr : round (-θ * Q) = z := by
    apply round_eq_iff.mpr
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hz
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
  rw [hr, show z = (r.val : ℤ) - round t * (Q : ℤ) from rfl, Int.sub_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.isLt)

/-- Uniform `L¹` bound for all `Q` samples of the shifted integer interval kernel.
No constraint on the shift, no loss depending on the starting point, and `C = 1`. -/
theorem sum_norm_shifted_geom_le (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (a : ℤ) (L : ℕ) :
    (∑ r : Fin Q, ‖∑ x ∈ Ico a (a + (L : ℤ)),
      e ((θ + (r.val : ℝ) / (Q : ℝ)) * (x : ℝ))‖) ≤ (L : ℝ) + (Q : ℝ)^2 := by
  classical
  let t (r : Fin Q) := θ + (r.val : ℝ) / Q
  let d (r : Fin Q) := |t r - (round (t r) : ℝ)|
  let near (r : Fin Q) := d r * Q < 1 / 2
  let K (r : Fin Q) := ‖intervalSum a L (t r)‖
  change (∑ r, K r) ≤ _
  have hc : (univ.filter near).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro r s hr hs
    apply Fin.ext
    exact_mod_cast (near_residue hQ θ r (mem_filter.mp hr).2).symm.trans
      (near_residue hQ θ s (mem_filter.mp hs).2)
  have hoff (r : Fin Q) (hr : ¬ near r) : K r ≤ (Q : ℝ) := by
    have hd : 1 / 2 ≤ d r * Q := le_of_not_gt hr
    have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
    have hdp : 0 < d r := (mul_pos_iff_of_pos_right hq).mp (by linarith only [hd])
    refine le_of_mul_le_mul_right ?_ (mul_pos two_pos hdp)
    have h := norm_intervalSum_mul_dist_le a L (t r)
    change K r * (2 * d r) ≤ 1 at h
    nlinarith only [hd, h]
  rw [← sum_filter_add_sum_filter_not univ near]
  have h₁ := sum_le_card_nsmul (univ.filter near) K (L : ℝ)
    (fun r _ => norm_intervalSum_le_length a L (t r))
  have h₂ := sum_le_card_nsmul (univ.filter fun r => ¬ near r) K (Q : ℝ)
    (fun r hr => hoff r (mem_filter.mp hr).2)
  have hc' : (univ.filter fun r => ¬ near r).card ≤ Q := by
    simpa only [card_univ, Fintype.card_fin] using card_filter_le univ (fun r => ¬ near r)
  rw [nsmul_eq_mul] at h₁ h₂
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ ≤ 1 * (L : ℝ) + (Q : ℝ) * Q := add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg L))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (Nat.cast_nonneg Q))
    _ = _ := by ring

/-- Negative grid sign, still with an arbitrary real offset. -/
theorem sum_norm_shifted_geom_sub_le (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (a : ℤ) (L : ℕ) :
    (∑ r : Fin Q, ‖∑ x ∈ Ico a (a + (L : ℤ)),
      e ((θ - (r.val : ℝ) / (Q : ℝ)) * (x : ℝ))‖) ≤ (L : ℝ) + (Q : ℝ)^2 := by
  have h (r : Fin Q) : ‖intervalSum a L (θ - (r.val : ℝ) / Q)‖ =
      ‖intervalSum a L (-θ + (r.val : ℝ) / Q)‖ := by
    rw [show θ - (r.val : ℝ) / Q = -(-θ + (r.val : ℝ) / Q) by ring,
      intervalSum_neg, Complex.norm_conj]
  change (∑ r : Fin Q, ‖intervalSum a L _‖) ≤ _
  simp_rw [h]
  exact sum_norm_shifted_geom_le Q hQ (-θ) a L

/-- Either sign for the rational-grid term. For an integer sign `k`, take `σ = (k : ℝ)`
and cast the hypothesis `|k| = 1` using `exact_mod_cast`. -/
theorem sum_norm_shifted_geom_signed_le (Q : ℕ) (hQ : 0 < Q) (θ σ : ℝ) (hσ : |σ| = 1)
    (a : ℤ) (L : ℕ) :
    (∑ r : Fin Q, ‖∑ x ∈ Ico a (a + (L : ℤ)),
      e ((θ + σ * ((r.val : ℝ) / Q)) * (x : ℝ))‖) ≤ (L : ℝ) + (Q : ℝ)^2 := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hσ with rfl | rfl
  · simpa only [one_mul] using sum_norm_shifted_geom_le Q hQ θ a L
  · simpa only [neg_one_mul, sub_eq_add_neg] using sum_norm_shifted_geom_sub_le Q hQ θ a L

/-- Closed integer interval version with its actual cardinality, including `b < a`. -/
theorem sum_norm_shifted_geom_Icc_le (Q : ℕ) (hQ : 0 < Q) (θ : ℝ) (a b : ℤ) :
    (∑ r : Fin Q, ‖∑ x ∈ Icc a b, e ((θ + (r.val : ℝ) / Q) * (x : ℝ))‖) ≤
      ((Icc a b).card : ℝ) + (Q : ℝ)^2 := by
  have hi : Ico a (a + ((Icc a b).card : ℤ)) = Icc a b := by
    ext x; rw [mem_Ico, mem_Icc, Int.card_Icc]; omega
  simpa only [hi] using sum_norm_shifted_geom_le Q hQ θ a (Icc a b).card

end E773.ShiftGeom5
