import Submission.SuffixBase
import Submission.Products

/-! # Saving from a fresh suffix

The squared progression bound and squared fresh density contribute
reciprocal moduli for the prefix and suffix. Only the few omitted digits
are lost from the active window.
-/
namespace Erdos66.Book
open Finset Real Filter

variable {B : Book} {q : Params} {b j : ℕ} {I U : Finset ℕ}

private lemma base_le_reach (h : B.Window q b b) (hj : j ≤ B.lo b) :
    (B.base j : ℝ) ≤ reach q b := by
  have hd : B.base j ∣ B.C b :=
    ⟨B.moduli (Ico j (B.lo b)), (prod_range_mul_prod_Ico B.D hj).symm⟩
  refine (Nat.cast_le.mpr (Nat.le_of_dvd (B.C_pos b) hd)).trans ?_
  rw [reach, ← log_le_iff_le_exp (Nat.cast_pos.mpr (B.C_pos b))]
  refine h.lowHi.trans ?_
  unfold Params.α
  have hb := Nat.cast_nonneg (α := ℝ) b
  linarith only [hb, mul_le_mul_of_nonneg_right q.hb' hb]

/-- Each squared fresh density times its modulus is the design factor `g`. -/
private lemma density_square (h : B.Window q b b) (hU : U ⊆ B.active b) :
    B.density U ^ 2 * (B.moduli U : ℝ) ≤ q.G := by
  refine le_trans ?_ (h.g_prod (hU.trans h.active_sub))
  rw [density, ← prod_pow, moduli, Nat.cast_prod, ← prod_mul_distrib]
  refine le_of_eq (prod_congr rfl fun i _ ↦ ?_)
  have hd : (B.D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.prime i).ne_zero
  rw [Design.g, div_pow, sq (B.D i : ℝ), ← div_div, div_mul_cancel₀ _ hd]

private lemma window_product (h : B.Window q b b) (hj : j ≤ B.lo b)
    (hI : I ⊆ B.active b) (hU : U ⊆ B.active b) (hd : Disjoint I U) :
    (B.C b : ℝ) * B.moduli U * B.moduli (range j ∪ I) * B.moduli (B.active b \ (I ∪ U)) =
      (B.P b : ℝ) * B.base j := by
  have dis : Disjoint (range j) I := disjoint_left.mpr fun _ hi hi' ↦
    (mem_range.mp hi).not_ge (hj.trans (mem_Ico.mp (hI hi')).1)
  have hp : B.P b = B.C b * B.moduli (B.active b) := (prod_range_mul_prod_Ico B.D h.overlap).symm
  norm_cast
  rw [hp]
  unfold base moduli
  rw [prod_union dis, ← prod_sdiff (union_subset hI hU), prod_union hd]
  ac_rfl

/-- Even after allowing for three missing digits, the top modulus is
exponentially larger than the reach of the distant blocks. -/
private lemma omitted_bound (h : B.Window q b b) {W : Finset ℕ} (hw : W ⊆ B.active b)
    (hc : W.card ≤ 3) :
    reach q b * B.moduli W ≤ exp (1 - 48/100 * q.α * b) * B.P b := by
  have hm : log (B.moduli W) ≤ 3 * (q.α*b/1000) := by
    rw [moduli, Nat.cast_prod, log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr (B.prime i).ne_zero)]
    refine (sum_le_card_nsmul _ _ (q.α*b/1000) ?_).trans ?_
    · intro i hi
      obtain ⟨hl, hu⟩ := mem_Ico.mp (hw hi)
      exact h.digit i (mem_Icc.mpr ⟨hl, hu.le⟩)
    · rw [nsmul_eq_mul]
      have := q.hα
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hW : 0 < (B.moduli W : ℝ) := Nat.cast_pos.mpr (B.moduli_pos _)
  have hP : 0 < (B.P b : ℝ) := Nat.cast_pos.mpr (B.P_pos _)
  rw [reach, ← log_le_log_iff (mul_pos (exp_pos _) hW) (mul_pos (exp_pos _) hP),
    log_mul (exp_pos _).ne' hW.ne', log_mul (exp_pos _).ne' hP.ne', log_exp, log_exp]
  linarith only [h.topHi, hm, mul_nonneg q.hα.le (Nat.cast_nonneg (α := ℝ) b)]

/-- The squared progression estimate times the squared fresh density,
before the polynomial factors. -/
private lemma suffix_ratio (h : B.Window q b b) (hj : j ≤ B.lo b)
    (hI : I ⊆ B.active b) (hU : U ⊆ B.active b) (hd : Disjoint I U)
    (hc : (B.active b \ (I ∪ U)).card ≤ 3) (hJ : (B.moduli (range j ∪ I) : ℝ) ≤ reach q b) :
    (1 + reach q b / B.moduli (range j ∪ I)) * B.density U ^ 2 ≤
      (B.C b : ℝ) / B.base j * (2 * q.G * exp (1 - 48/100 * q.α * b)) := by
  have hpos : 0 < (B.moduli (range j ∪ I) : ℝ) := Nat.cast_pos.mpr (B.moduli_pos _)
  have hb : 0 < (B.base j : ℝ) := Nat.cast_pos.mpr (B.base_pos _)
  let E := exp (1 - 48/100 * q.α * b)
  have hr : reach q b / B.moduli (range j ∪ I) ≤
      (B.C b : ℝ) / B.base j * (B.moduli U * E) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos hb]
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (B.moduli_pos (B.active b \ (I ∪ U))))
    rw [mul_right_comm (reach q b)]
    refine (mul_le_mul_of_nonneg_right (omitted_bound h sdiff_subset hc) hb.le).trans_eq ?_
    rw [mul_assoc, ← window_product h hj hI hU hd]
    simp only [E, mul_assoc, mul_comm, mul_left_comm]
  calc
    _ ≤ 2 * ((B.C b : ℝ) / B.base j * (B.moduli U * E)) * B.density U ^ 2 := by
      rw [two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add (((one_le_div hpos).mpr hJ).trans hr) hr)
        (sq_nonneg _)
    _ = (B.C b : ℝ) / B.base j * (2 * (B.density U ^ 2 * B.moduli U) * E) := by ac_rfl
    _ ≤ _ := by gcongr; exact density_square h hU

private lemma quartic_bound {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    ∀ᶠ b : ℕ in atTop, K * (b+1:ℝ)^4 ≤ exp (r*b) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop 4 hr).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [ht.bound (show 0 < (K * 2^4)⁻¹ by positivity), eventually_ge_atTop 1] with b h hb
  simp only [Function.comp_apply, norm_pow, Real.norm_natCast,
    Real.norm_of_nonneg (exp_pos _).le] at h
  calc
    _ ≤ K * (2*b:ℝ)^4 := by
      gcongr
      rw [two_mul]
      exact add_le_add le_rfl (Nat.one_le_cast.mpr hb)
    _ = K * 2^4 * (b:ℝ)^4 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := (le_inv_mul_iff₀ (by positivity)).mp h

/-- Spend one tenth of `α b` on all fixed and polynomial factors, leaving
more than one third for the square of `farCost`. -/
private lemma saving_room (q : Params) (t : ℕ) : ∀ᶠ b : ℕ in atTop,
    ((1+(q.L:ℝ)*t) * (100*(b+1:ℝ)^2))^2 * (2 * q.G * exp (1 - 48/100 * q.α * b)) ≤
      exp (-(q.α*b)/6)^2 := by
  let K : ℝ := ((1+(q.L:ℝ)*t) * 100)^2 * (2 * q.G) * exp 1
  have hK : 0 < K := by
    have : 0 < (q.G:ℝ) := Nat.cast_pos.mpr q.hG
    unfold K
    positivity
  have hr : 0 < q.α/10 := div_pos q.hα (by norm_num)
  filter_upwards [quartic_bound hK hr] with b hb
  calc
    _ = K * (b+1:ℝ)^4 * exp (-(48/100 * q.α * b)) := by
      rw [sub_eq_add_neg, exp_add]
      unfold K
      ring
    _ ≤ exp (q.α/10*b) * exp (-(48/100 * q.α * b)) :=
      mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, sq, ← exp_add, exp_le_exp]
      linarith only [mul_nonneg q.hα.le (Nat.cast_nonneg (α := ℝ) b)]

/-- Progression sparsity on the shared prefix and fresh density on the
suffix together give the distant-block saving. -/
theorem far_saving : FarSaving := by
  intro q t
  filter_upwards [saving_room q t] with b hb
  intro B h j hj
  refine ⟨base_le_reach h hj, ?_⟩
  intro I U hI hU hd hc hJ
  have hn : 0 < reach q b := exp_pos _
  rw [← mul_assoc, farCost]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), mul_pow (√_), sq_sqrt (by positivity), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (suffix_ratio h hj hI hU hd hc hJ) (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Erdos66.Book
