import Submission.Proof.W31.SignedMain

/-!
# The ordinary signed main at bounded energy

Distinct passed paths give distinct positive integers at most the energy.
This bounds the signed sum without needing to estimate any cancellation.
For `ell ≥ 1` the logarithmic summand of the weight is nonnegative, so its
reciprocal-square summand gives a uniform positive floor at bounded energy.
-/
set_option autoImplicit false

namespace Pass31
open Finset Real

/-- The descending prime list recovers its length from the product, including at `1`. -/
theorem Passes.cardFactors_prod {s : State} {ps : List ℕ} (h : Passes s ps) :
    ArithmeticFunction.cardFactors ps.prod = ps.length := by
  simpa only [ArithmeticFunction.cardFactors_apply, List.length_reverse] using
    (congrArg List.length h.eq_reverse_primeFactorsList).symm

/-- On each passed path the squarefree product has exactly the path's alternating sign. -/
theorem Passes.moebius_prod {s : State} {ps : List ℕ} (h : Passes s ps) :
    ArithmeticFunction.moebius ps.prod = (-1 : ℤ)^ps.length := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree h.squarefree_prod, h.cardFactors_prod]

/-- The ordinary main in integer coordinates: no multiplicities and no state hypotheses. -/
theorem ordinaryMain_eq_sum_pathProducts (s : State) : ordinaryMain s =
    ∑ d ∈ s.pathProducts, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / d := by
  rw [ordinaryMain, sum_pathProducts]
  apply sum_congr rfl
  intro ps hp
  simp only [(mem_paths.mp hp).moebius_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The empty product is included; `1 ≤ s.E` ensures it meets the upper cut. -/
theorem pathProducts_subset_Ioc {s : State} (hE : 1 ≤ s.E) :
    s.pathProducts ⊆ Ioc 0 ⌊s.E⌋₊ := by
  intro d hd
  obtain ⟨ps, hps, rfl⟩ := mem_image.mp hd
  have h := mem_paths.mp hps
  exact mem_Ioc.mpr ⟨h.prod_pos, Nat.le_floor (h.prod_le hE)⟩

/-- Each signed summand has absolute value at most one, and each integer in
`(0, ⌊E⌋]` indexes at most one summand. -/
theorem abs_ordinaryMain_le_E {s : State} (hE : 1 ≤ s.E) : |ordinaryMain s| ≤ s.E := by
  unfold ordinaryMain
  calc
    _ ≤ ∑ ps ∈ s.paths, |(-1 : ℝ)^ps.length / (ps.prod : ℝ)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ps ∈ s.paths, (1 : ℝ) := by
      apply sum_le_sum
      intro ps hp
      have hp1 : (1 : ℝ) ≤ ps.prod := by
        exact_mod_cast (show 1 ≤ ps.prod from (mem_paths.mp hp).prod_pos)
      simp only [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (zero_le_one.trans hp1)]
      exact (div_le_one (zero_lt_one.trans_le hp1)).2 hp1
    _ = (s.pathProducts.card : ℝ) := by simp [card_pathProducts]
    _ ≤ ((Ioc (0 : ℕ) ⌊s.E⌋₊).card : ℝ) := by
      exact_mod_cast card_le_card (pathProducts_subset_Ioc hE)
    _ ≤ s.E := by simpa only [Nat.card_Ioc, Nat.sub_zero] using Nat.floor_le (zero_le_one.trans hE)

/-- No state hypotheses: `V ≤ 1` and the normalized profile is between zero and `2/c ≤ 4`. -/
theorem abs_ordinaryModel_le_four (s : State) : |ordinaryModel s| ≤ 4 := by
  obtain ⟨hn, hu⟩ := Profile4.G_bounds s.σ s.param
  rw [ordinaryModel, abs_mul, abs_of_pos (Profile4.V_pos _), abs_of_nonneg hn]
  calc
    _ ≤ Profile4.G s.σ s.param := mul_le_of_le_one_left hn (Profile4.V_le_one _)
    _ ≤ 2 / Profile4.c := hu
    _ ≤ _ := (div_le_iff₀ Profile4.c_pos).2 (by linarith only [Profile4.half_le_c])

/-- A state-independent lower bound for the weight on `1 ≤ ell ≤ L`.
Only the reciprocal-square summand is needed, including at `ell = 1`. -/
theorem ordinaryWeight_lower_of_ell_le {A B L : ℝ} {s : State}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : s.Good) (h₁ : 1 ≤ s.ell) (hL : s.ell ≤ L) :
    B * Profile4.bar (L / log 2) / L^2 ≤ ordinaryWeight A B s := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hu : s.param ≤ L / log 2 := calc
    s.param ≤ s.ell / log 2 := div_le_div_of_nonneg_left (Good.ell_pos hs).le hlog
      (log_le_log zero_lt_two (by exact_mod_cast hs.1))
    _ ≤ _ := div_le_div_of_nonneg_right hL hlog.le
  have hpos : 0 < 1 + s.param := by linarith only [Good.one_le_param hs]
  have hb : Profile4.bar (L / log 2) ≤ Profile4.bar s.param :=
    inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le (by linarith only [hu]) 2)
  calc
    _ ≤ B * Profile4.bar s.param / s.ell^2 := div_le_div₀
      (mul_nonneg hB (inv_nonneg.mpr (sq_nonneg _))) (mul_le_mul_of_nonneg_left hb hB)
      (sq_pos_of_pos (Good.ell_pos hs)) (pow_le_pow_left₀ (Good.ell_pos hs).le hL 2)
    _ ≤ ordinaryWeight A B s := div_le_div_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg hA (log_nonneg h₁)) (Profile4.Hc_pos ..).le)) (sq_nonneg _)

/-- Finite-energy terminal estimate for the ordinary signed comparison. `ET` is
arbitrary, and the multiplier is chosen before the state and works in both phases. -/
theorem ordinaryMain_bottom (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (ET : ℝ) :
    ∃ d ≥ (1 : ℝ), ∀ s : State, s.Good → s.E ≤ ET → 1 ≤ s.ell →
      |ordinaryMain s - ordinaryModel s| ≤ d * ordinaryWeight A B s := by
  let L := max 2 (log ET)
  let m := B * Profile4.bar (L / log 2) / L^2
  have hL : 0 < L := zero_lt_two.trans_le (le_max_left ..)
  have hm : 0 < m := by
    have hl2 : 0 < log 2 := log_pos one_lt_two
    have hp : 0 < 1 + L / log 2 := by positivity
    exact div_pos (mul_pos hB (inv_pos.mpr (sq_pos_of_pos hp))) (sq_pos_of_pos hL)
  let d := max 1 ((ET + 4) / m)
  have hd : 1 ≤ d := le_max_left ..
  refine ⟨d, hd, ?_⟩
  intro s hs hET h₁
  have hE : 1 ≤ s.E := le_trans (by exact_mod_cast one_le_two.trans hs.1) hs.2
  have hell : s.ell ≤ L := (log_le_log (zero_lt_one.trans_le hE) hET).trans (le_max_right ..)
  calc
    _ ≤ |ordinaryMain s| + |ordinaryModel s| := abs_sub _ _
    _ ≤ ET + 4 := add_le_add ((abs_ordinaryMain_le_E hE).trans hET) (abs_ordinaryModel_le_four s)
    _ ≤ d * m := (div_le_iff₀ hm).mp (le_max_right ..)
    _ ≤ _ := mul_le_mul_of_nonneg_left (ordinaryWeight_lower_of_ell_le hA.le hB.le hs h₁ hell)
      (zero_le_one.trans hd)

end Pass31
