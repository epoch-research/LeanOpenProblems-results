import Submission.Proof.Cut13

/-! # Total variation and endpoint costs for a normalized Dirichlet series

With `L=log x`, the absolute weight is `(log n/L)^k n^(-1-1/L)`.
The constants in this module may depend on the log moment `k`, but the
powers of `L` in the total-variation and tail bounds do not.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Fejer13
open Real Finset

noncomputable def wt (k : ℕ) (L : ℝ) (n : ℕ) : ℝ := (log n/L)^k * (n:ℝ)^(-(1+1/L))
noncomputable def momentCost (k : ℕ) : ℝ := 4^k * (k.factorial:ℝ)
lemma Cpos (k : ℕ) : 0 < momentCost k := by unfold momentCost; positivity
lemma logNat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n with _|n
  · simp
  · exact log_nonneg (by norm_cast; omega)
lemma wt_nonneg (k : ℕ) {L : ℝ} (hL : 0<L) (n : ℕ) : 0 ≤ wt k L n :=
  mul_nonneg (pow_nonneg (div_nonneg (logNat_nonneg n) hL.le) _) (rpow_nonneg (Nat.cast_nonneg _) _)

lemma pseries_mass {b : ℝ} (hb : 0<b) : (∑' n : ℕ, (n:ℝ)^(-1-b)) ≤ 1 + 1/b := by
  have hs : -1-b < -1 := by linarith
  have h := AntitoneOn.abs_tsum_sub_sum_range_le_integral (f:=fun x => x^(-1-b)) (N:=2)
    (by decide) (fun x hx _ _ hxy => rpow_le_rpow_of_nonpos (by simp_all [Set.mem_Ici]; linarith) hxy (by linarith))
    (by norm_num; exact integrableOn_Ioi_rpow_of_lt hs zero_lt_one)
    (by intro t ht; norm_num [Set.mem_Ioi] at ht; positivity)
  norm_num [sum_range_succ,zero_rpow (by linarith : -1-b ≠ 0)] at h
  rw [integral_Ioi_rpow_of_lt hs zero_lt_one,one_rpow] at h
  have hx : -(1:ℝ)/(-1-b+1) = 1/b := by rw [show -1-b+1 = -b by ring,neg_div_neg_eq]
  linarith [(le_abs_self ((∑' n : ℕ, (n:ℝ)^(-1-b))-1)).trans (h.trans_eq hx)]

lemma wt_zero (k : ℕ) {L : ℝ} (hL : 0<L) : wt k L 0 = 0 := by
  unfold wt
  rw [Nat.cast_zero,zero_rpow (by linarith [one_div_pos.mpr hL] : -(1+1/L) ≠ 0),mul_zero]

/-- The exponential-budget split spends one quarter on the log moment,
one half on a convergent majorant and one quarter on the tail. -/
lemma wt_damp (k : ℕ) {L : ℝ} (hL : 0<L) (n : ℕ) :
    wt k L n ≤ momentCost k * (exp (-(log n/L)/4) * (n:ℝ)^(-1-1/(2*L))) := by
  rcases eq_or_ne n 0 with rfl|hn
  · rw [wt_zero _ hL]; exact mul_nonneg (Cpos _).le (mul_nonneg (exp_pos _).le (rpow_nonneg (Nat.cast_nonneg _) _))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let r := log n/L
  have hr : 0 ≤ r := div_nonneg (logNat_nonneg n) hL.le
  have hfac : (0:ℝ) < k.factorial := by positivity
  have hh := (div_le_iff₀ hfac).mp (pow_div_factorial_le_exp (r/4) (by positivity) k)
  have hp : r^k ≤ momentCost k * exp (r/4) := calc
    _ = 4^k*(r/4)^k := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 4^k)).trans_eq (by unfold momentCost; ring)
  unfold wt
  rw [rpow_def_of_pos hn',rpow_def_of_pos hn']
  apply (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add,← exp_add]
  congr 2
  unfold r
  ring

/-- Absolute harmonic majorant, uniform in the log moment up to `momentCost`. -/
lemma wt_harm (k : ℕ) {L : ℝ} (hL : 0<L) (n : ℕ) : wt k L n ≤ momentCost k/n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [wt_zero _ hL]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfac := Cpos k
  have hd : exp (-(log n/L)/4) ≤ 1 := exp_le_one_iff.mpr (by have h := div_nonneg (logNat_nonneg n) hL.le; linarith)
  calc _ ≤ _ := wt_damp k hL n
       _ ≤ momentCost k * (1 * (n:ℝ)^(-(1:ℝ))) := by
         have hnon : 0 ≤ 1/(2*L) := by positivity
         exact mul_le_mul_of_nonneg_left (mul_le_mul hd (rpow_le_rpow_of_exponent_le hn' (by linarith)) (rpow_nonneg (Nat.cast_nonneg _) _) zero_le_one) hfac.le
       _ = _ := by rw [rpow_neg (Nat.cast_nonneg _),rpow_one,one_mul,div_eq_mul_inv]

/-- Simultaneous summability and adaptive tail cost: to bound all terms take
`T=0`; terms with `T>P/2` receive `exp(-P/8)` in the first-half-turn rule. -/
theorem tail_mass {a : ℕ → ℂ} (k : ℕ) {L : ℝ} (hL : 0<L) (ha : ∀ n, ‖a n‖ ≤ wt k L n) (T : ℝ) :
    Summable (fun n : ℕ => if T ≤ log n/L then ‖a n‖ else 0) ∧
    (∑' n : ℕ, if T ≤ log n/L then ‖a n‖ else 0) ≤ momentCost k * exp (-T/4) * (1+2*L) := by
  have hb : 0 < 1/(2*L) := by positivity
  have hc := (Cpos k).le
  have he (n : ℕ) : (if T ≤ log n/L then ‖a n‖ else 0) ≤ momentCost k * exp (-T/4) * (n:ℝ)^(-1-1/(2*L)) := by
    split_ifs with hh
    · refine (ha n).trans ((wt_damp k hL n).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (rpow_nonneg (Nat.cast_nonneg _) _)) hc
    · positivity
  have hs := (summable_nat_rpow.mpr (by linarith : -1-1/(2*L) < -1)).mul_left (momentCost k*exp (-T/4))
  have h0 (n : ℕ) : 0 ≤ (if T ≤ log n/L then ‖a n‖ else 0) := by split <;> positivity
  have hsum := Summable.of_nonneg_of_le h0 he hs
  refine ⟨hsum,(hsum.tsum_le_tsum he hs).trans ?_⟩
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using pseries_mass hb

theorem full_mass {a : ℕ → ℂ} (k : ℕ) {L : ℝ} (hL : 0<L) (ha : ∀ n, ‖a n‖ ≤ wt k L n) :
    Summable (fun n => ‖a n‖) ∧ (∑' n, ‖a n‖) ≤ momentCost k * (1+2*L) := by
  simpa [div_nonneg (logNat_nonneg _) hL.le] using tail_mass k hL ha 0

/-- Absolute Dirichlet mass in a thin two-sided log strip. Includes the
unavoidable `+1` rounding cost, written as the inverse left endpoint. -/
theorem strip_mass {a : ℕ → ℂ} {C : ℝ} (hC : 0≤C) (ha : ∀ n, ‖a n‖ ≤ C/n)
    (U : ℝ) {η : ℝ} (he : 0≤η) (hη : 2*η≤1) :
    (∑' n : ℕ, if |log n-U| ≤ η then ‖a n‖ else 0) ≤ C*(4*η + exp (η-U)) := by
  let l := exp (U-η)
  let u := exp (U+η)
  have hl : 0 < l := exp_pos _
  have hu : 0 < u := exp_pos _
  have hle : l ≤ u := exp_le_exp.mpr (by linarith)
  have hmem (n : ℕ) (hn : 0<n) (hh : |log n-U| ≤ η) : n ∈ Icc ⌈l⌉₊ ⌊u⌋₊ := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [mem_Icc,Nat.ceil_le,Nat.le_floor_iff hu.le]
    rw [← exp_log hp]
    exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp hh).1]),exp_le_exp.mpr (by linarith [(abs_le.mp hh).2])⟩
  have hcard : ((Icc ⌈l⌉₊ ⌊u⌋₊).card:ℝ) ≤ u-l+1 := by
    rw [Nat.card_Icc]
    by_cases h : ⌈l⌉₊ ≤ ⌊u⌋₊ + 1
    · rw [Nat.cast_sub h,Nat.cast_add_one]; linarith [Nat.le_ceil l,Nat.floor_le hu.le]
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]; linarith
  have hs : (∑' n : ℕ, if |log n-U| ≤ η then ‖a n‖ else 0) =
      ∑ n ∈ Icc ⌈l⌉₊ ⌊u⌋₊, if |log n-U| ≤ η then ‖a n‖ else 0 := by
    apply tsum_eq_sum
    intro n hn
    split_ifs with h
    · rcases eq_or_ne n 0 with rfl|hn'
      · exact le_antisymm (by simpa using ha 0) (norm_nonneg _)
      · exact False.elim (hn (hmem n (Nat.pos_of_ne_zero hn') h))
    · rfl
  rw [hs]
  calc
    _ ≤ ∑ _n ∈ Icc ⌈l⌉₊ ⌊u⌋₊, C/l := by
      apply sum_le_sum; intro n hn
      have hl' : l ≤ (n:ℝ) := Nat.ceil_le.mp (mem_Icc.mp hn).1
      split_ifs
      · exact (ha n).trans (div_le_div_of_nonneg_left hC hl hl')
      · positivity
    _ ≤ (u-l+1)*(C/l) := by simpa using mul_le_mul_of_nonneg_right hcard (div_nonneg hC hl.le)
    _ = C*(exp (2*η)-1 + exp (η-U)) := by
      have h1 : u/l = exp (2*η) := by rw [← exp_sub]; congr 1; ring
      have h2 : 1/l = exp (η-U) := by rw [one_div,← exp_neg,neg_sub]
      rw [← h1,← h2]; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      have hz : |2*η| ≤ 1 := by rwa [abs_of_nonneg (by linarith)]
      have he' := (le_abs_self _).trans (abs_exp_sub_one_le hz)
      rw [abs_of_nonneg (by linarith : 0≤2*η)] at he'
      linarith

end Fejer13
