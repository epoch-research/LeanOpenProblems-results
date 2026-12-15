import Submission.Sieve

/-!
# Erdős Problem 821: Min-Exponent Smooth-Count Direct Harmonic-Cancellation Theorems
-/

open Nat

namespace Erdos821

/-- Min-Exponent Smooth-Count (`K_min.card ≤ e + 1` for `min (x / w) (x / y₂) ≤ 2 ^ e` via
`card_Icc_filter_smooth_le_pow` at `a₁ = 1`!) Direct Smooth-Harmonic-Cancellation Selberg Bound
at node `u`:
bounds `K_min.card` by `e + 1` where `min (x / w) (x / y₂) ≤ 2 ^ e` (so `e = min b (2 * m + 1 - a₂)`),
improving `b + 1` to `min b (2 * m + 1 - a₂) + 1`! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_one_min_smooth_count_direct_cancel_selberg
    {x w y₂ b e u j M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hy₂ : 1 ≤ y₂)
    (h_min_e : min (x / w) (x / y₂) ≤ 2 ^ e)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ 1)))
    (hjy₂ : 2 ^ j ≤ y₂) (hjM : 2 ^ j ≤ M) (hbM : 2 ^ b ≤ M) (hMz : M * M ≤ z) :
    let U_b := (Finset.Icc (1 : ℕ) (2 ^ b)).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ 1)) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1)),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
        (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) +
        2 * ((e : ℝ) + 1) * (z : ℝ) ^ 4 := by
  intro U_b
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow.trans hjM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let P₁ := ∏ q ∈ primesUpTo (2 ^ 1), q
  have hP₁_le : ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ ((2 : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_le_two
  have h_eq_nat :=
    sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := 2 ^ 1) hu hw hy₂
  have h_eq_real :
      (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1)),
        ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) =
      ∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ) := by
    exact_mod_cast h_eq_nat
  rw [h_eq_real]
  have h1_mem_Ub : 1 ∈ U_b := by
    dsimp [U_b]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.one_le_two_pow⟩, by simp, by simp⟩
  have hUb_pos : 0 < ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_Ub
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hUb_le_S₂ : (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro u' hu'
    dsimp [U_b, S₂] at hu' ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hu' ⊢
    exact ⟨⟨hu'.1.1, hu'.1.2.trans hbM⟩, hu'.2.2⟩
  have h_dyadic_sub : Finset.Icc 1 (2 ^ j) ⊆ S₂ := by
    intro m hm
    dsimp [S₂]
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
    refine ⟨⟨hm1, hmj.trans hjM⟩, ?_⟩
    intro p hp
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨hp_prime.pos, (hpm.trans hmj).trans hjy₂⟩, hp_prime⟩
  have h_dyadic_le_S₂ : ((j : ℝ) + 2) / 2 ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    have h1 : ((j : ℝ) + 2) / 2 = 1 + (j : ℝ) / 2 := by ring
    rw [h1]
    exact (le_sum_Icc_two_pow_inv j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h_dyadic_sub (fun _ _ _ => by positivity))
  have h_prod_S₂ :
      (((j : ℝ) + 2) / 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) ≤
        (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul h_dyadic_le_S₂ hUb_le_S₂ hUb_pos.le (by positivity)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_term :
      (∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
        ∑ k ∈ K_min,
          ((8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
              (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) +
            2 * (z : ℝ) ^ 4) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_filter.mp hk with ⟨hk_icc, hk_smooth⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
    have hku1 : 1 ≤ k * u := Nat.mul_pos hk1 hu
    have h_sel := card_roughMultiplierSieveSet_le_smooth_harmonic_selberg
      (x := x) (y := y₂) hku1 hw hM_pos hMz
    have h_cop : Nat.Coprime k u := by
      rw [← Nat.disjoint_primeFactors (by omega) (by omega)]
      exact Disjoint.mono_left hk_smooth hu_rough.symm
    have h_tot : (k * u).totient = k.totient * u.totient := Nat.totient_mul h_cop
    refine le_trans h_sel (add_le_add ?_ le_rfl)
    have hk_tot_pos : (0 : ℝ) < (k.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hk1
    have hu_tot_pos : (0 : ℝ) < (u.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hu
    have hku_tot_pos : (0 : ℝ) < ((k * u).totient : ℝ) ^ 2 := by positivity
    have h_denom_le :
        ((k * u).totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) ≤
          ((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_prod_S₂ hku_tot_pos.le
    have h_lhs_denom_pos :
        0 < ((k * u).totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) := by positivity
    calc
      4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
          (((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2)
        ≤ 4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
            (((k * u).totient : ℝ) ^ 2 *
              ((((j : ℝ) + 2) / 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) h_lhs_denom_pos h_denom_le
      _ = (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) := by
          rw [h_tot]
          push_cast
          field_simp [hk_tot_pos.ne', hu_tot_pos.ne', hj_pos.ne', hUb_pos.ne']
          ring
  refine le_trans h_term ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have h_sum_K_le :
        (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤ 512 := by
      have h_raw : (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤
          256 * ((P₁ : ℝ) / (P₁.totient : ℝ)) :=
        sum_Icc_filter_primesUpTo_div_totient_sq_le_mul_div_totient K (2 ^ 1)
      have h2 : (((2 : ℕ) : ℝ)) = 2 := by norm_num
      linarith [h_raw, hP₁_le, h2]
    calc
      (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
          (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
          (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2)
        ≤ (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) * 512 :=
          mul_le_mul_of_nonneg_left h_sum_K_le (by positivity)
      _ = 4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hKe : K ≤ 2 ^ e := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu) (by omega)
      have h_uy : x / (u * y₂) ≤ x / y₂ :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left y₂ hu) (by omega)
      exact (min_le_min h_uw h_uy).trans h_min_e
    have h_card_nat : K_min.card ≤ e + 1 := by
      have h_pow := card_Icc_filter_smooth_le_pow (P := primesUpTo (2 ^ 1)) hKe
      have hP_card : (primesUpTo 2).card = 1 := by decide
      simpa [K_min, hP_card] using h_pow
    have h_card_real : (K_min.card : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast h_card_nat
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((e : ℝ) + 1) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * ((e : ℝ) + 1) * (z : ℝ) ^ 4 := by ring

/-- Min-Exponent Smooth-Count (`e = min b (2 * m + 1 - a₂)`) Direct `a₁ = 1`
Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
replaces `b + 1` in `h_tail` with `min b (2 * m + 1 - a₂) + 1`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed
    {m a₂ b j : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail :
      48 * (m + 1) * (min b (2 * m + 1 - a₂) + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let e := min b (2 * m + 1 - a₂)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ 1)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let M := 2 ^ (max b j)
  let z := 2 ^ (2 * max b j)
  have hb_le : b ≤ 2 * m + 1 := by omega
  have hjy₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) hja₂
  have hjM : 2 ^ j ≤ M := Nat.pow_le_pow_right (by decide) (le_max_right b j)
  have hbM : 2 ^ b ≤ M := Nat.pow_le_pow_right (by decide) (le_max_left b j)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h_min_e : min (x / w) (x / 2 ^ a₂) ≤ 2 ^ e := by
    have h_xw : x / w = 2 ^ b := by
      dsimp [x, w]
      rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
      congr 1
      omega
    have h_xa₂ : x / 2 ^ a₂ ≤ 2 ^ (2 * m + 1 - a₂) := by
      dsimp [x]
      by_cases ha₂_le : a₂ ≤ 2 * m + 1
      · exact le_of_eq (Nat.pow_div ha₂_le (by decide))
      · have h_lt : 2 ^ (2 * m + 1) < 2 ^ a₂ :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt h_lt]
        exact Nat.zero_le _
    dsimp [e]
    rcases le_total b (2 * m + 1 - a₂) with h_le | h_le
    · rw [min_eq_left h_le, ← h_xw]
      exact min_le_left _ _
    · rw [min_eq_right h_le]
      exact (min_le_right _ _).trans h_xa₂
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) (a₁ := 1) (a₂ := a₂) le_rfl ha₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm (le_rfl : 1 ≤ 1)
  rw [mul_one] at h_base
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h1_mem_Ub : 1 ∈ U_b := by
    dsimp [U_b]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.one_le_two_pow⟩, by simp, by simp⟩
  have hUb_pos : 0 < ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_Ub
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hUb_card_nat : U_b.card ≤ 2 ^ b := by
    have h1 : U_b.card ≤ (Finset.Icc 1 (2 ^ b)).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact h1
  have hUb_card_real : (U_b.card : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hUb_card_nat
  have h_Ub_eq :
      U_b = (Finset.Icc 1 (2 ^ b)).filter
        (fun u' => u'.primeFactors ⊆ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ 1)) := by
    ext u'
    dsimp [U_b]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.subset_sdiff]
    tauto
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤
        256 * ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ) := by
    have h_raw := sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv
      (primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ 1)) (2 ^ b)
    rw [← h_Ub_eq] at h_raw
    exact h_raw
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) +
            2 * ((e : ℝ) + 1) * (z : ℝ) ^ 4 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    exact sum_roughMultiplierSieveSet_w_mul_le_one_min_smooth_count_direct_cancel_selberg
      hu1 hw_pos Nat.one_le_two_pow h_min_e hu_rough hjy₂ hjM hbM hMz
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * (x : ℝ) / ((j : ℝ) + 2) +
          ((2 ^ b : ℕ) : ℝ) * (2 * ((e : ℝ) + 1) * (z : ℝ) ^ 4) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b,
            4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
              (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) =
          (4096 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum (f := fun u : ℕ => (u : ℝ) / (u.totient : ℝ) ^ 2)]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
              (256 * ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * (x : ℝ) / ((j : ℝ) + 2) := by
            field_simp [hj_pos.ne', hUb_pos.ne']
            ring
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hUb_card_real (by positivity)
  have h_main :
      1048576 * (x : ℝ) / ((j : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj_pos (by positivity)]
    have h_quad_real : 25165824 * ((m : ℝ) + 1) ≤ (j : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      ((2 ^ b : ℕ) : ℝ) * (2 * ((e : ℝ) + 1) * (z : ℝ) ^ 4) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * (e + 1) * 2 ^ b * z ^ 4 ≤ x := by
      calc
        48 * (m + 1) * (e + 1) * 2 ^ b * z ^ 4
          ≤ 2 ^ (2 * m + 1 - b - 8 * max b j) * 2 ^ b * (2 ^ (2 * max b j)) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_tail)
        _ = 2 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
    have h_pow_real :
        48 * ((m : ℝ) + 1) * ((e : ℝ) + 1) * ((2 ^ b : ℕ) : ℝ) * (z : ℝ) ^ 4 ≤ (x : ℝ) := by
      exact_mod_cast h_pow_nat
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h_rem_total :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        (x : ℝ) / (12 * ((m : ℝ) + 1)) := by
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h_add :
        (x : ℝ) / (24 * ((m : ℝ) + 1)) + (x : ℝ) / (24 * ((m : ℝ) + 1)) =
          (x : ℝ) / (12 * ((m : ℝ) + 1)) := by
      field_simp [hm_ne]
      ring
    linarith [h_sum_rem, h_main, h_err, h_add]
  have h_base_real :
      (x : ℝ) ≤
        6 * ((m : ℝ) + 1) *
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ 1) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ 1) (k * 1)).card : ℝ)) ≤
        ((roughCofactorShiftedPrimes (2 ^ a₂) w (2 ^ (2 * m + 2))).card : ℝ) +
          (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) := by
    exact_mod_cast h_tree
  have h_comb_real :
      (x : ℝ) ≤
        12 * ((m : ℝ) + 1) *
          ((roughCofactorShiftedPrimes (2 ^ a₂) w (2 ^ (2 * m + 2))).card : ℝ) := by
    have hm1_pos : (0 : ℝ) < 12 * ((m : ℝ) + 1) := by positivity
    have h_mul_rem := mul_le_mul_of_nonneg_left h_rem_total hm1_pos.le
    have h_cancel :
        12 * ((m : ℝ) + 1) * ((x : ℝ) / (12 * ((m : ℝ) + 1))) = (x : ℝ) :=
      mul_div_cancel₀ (x : ℝ) hm1_pos.ne'
    have h_mul_tree :=
      mul_le_mul_of_nonneg_left h_tree_real (by positivity : (0 : ℝ) ≤ 6 * ((m : ℝ) + 1))
    linarith
  exact_mod_cast h_comb_real

/-- Min-Exponent Smooth-Count (`e = min b (2 * m + 1 - a₂)`) Direct `a₁ = 1`
Harmonic-Cancellation Theorem for `smoothShiftedPrimes`:
when `a₂ ≥ 2 * m + 1`, `min b (2 * m + 1 - a₂) + 1 = 1`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed
    {m a₂ b j : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_ge : 2 * m + 1 - b ≤ a₂)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail :
      48 * (m + 1) * (min b (2 * m + 1 - a₂) + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed
      hm ha₂ hja₂ hbj_le h_quad h_tail
  have h_pow_le : 2 ^ (2 * m + 1 - b) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) ha₂_ge
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_one_min_smooth_count_direct_cancel_closed
    {m a₂ b j m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail :
      48 * (m + 1) * (min b (2 * m + 1 - a₂) + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed
      hm ha₂ hja₂ hbj_le h_quad h_tail
  have h_pos : 0 < 12 * (m + 1) := by omega
  have h_card :
      (((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1) ≤
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card :=
    Nat.le_of_mul_le_mul_left (h_pigeonhole.trans h_rc) h_pos
  have hk_ge1 : 1 ≤ k := by
    dsimp [k]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hsq : a₂ ^ 2 + 2 ≤ 2 ^ a₂ := sq_add_two_le_two_pow ha₂_ge5
    nlinarith
  have hPk : (primesUpTo (2 ^ a₂)).card ≤ k := card_primesUpTo_two_pow_le_div a₂
  have haw : 2 ^ a₂ ≤ 2 ^ (2 * m + 1 - b) := Nat.pow_le_pow_right (by decide) ha₂_w
  exact exists_totient_fiber_gt_of_roughCofactorShiftedPrimes_linear_k
    hk_ge1 hPk (by omega : 1 ≤ 2 * m + 2) haw h_card

/-- Direct totient-fiber lower bound from
`smoothShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_one_min_smooth_count_direct_cancel_closed
    {m a₂ b j m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_ge : 2 * m + 1 - b ≤ a₂)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail :
      48 * (m + 1) * (min b (2 * m + 1 - a₂) + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_one_min_smooth_count_direct_cancel_closed
      hm ha₂ hja₂ hbj_le ha₂_ge h_quad h_tail
  have h_pos : 0 < 12 * (m + 1) := by omega
  have h_card :
      (1 + k) * (3 * (2 * m + 3) * m₀ + 1) ≤
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card :=
    Nat.le_of_mul_le_mul_left (h_pigeonhole.trans h_sm) h_pos
  have hk_ge1 : 1 ≤ k := by
    dsimp [k]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hsq : a₂ ^ 2 + 2 ≤ 2 ^ a₂ := sq_add_two_le_two_pow ha₂_ge5
    nlinarith
  have hPk : (primesUpTo (2 ^ a₂)).card ≤ k := card_primesUpTo_two_pow_le_div a₂
  have hU_card : ({1} : Finset ℕ).card ≤ 1 := by simp
  have h_sum :
      (1 + k) * (3 * (2 * m + 2 + 1) * m₀ + 1) ≤
        ∑ u ∈ ({1} : Finset ℕ), (smoothCofactorShiftedPrimes (2 ^ a₂) u (2 ^ (2 * m + 2))).card := by
    rw [Finset.sum_singleton, smoothCofactorShiftedPrimes_one]
    exact h_card
  exact exists_totient_fiber_gt_of_sum_smoothCofactorShiftedPrimes_ge_linear_k
    hk_ge1 hPk (by omega : 1 ≤ 2 * m + 2) hU_card
    (fun u hu => by
      rw [Finset.mem_singleton.mp hu]
      simp)
    (fun u hu => by
      rw [Finset.mem_singleton.mp hu, Nat.div_one])
    h_sum

end Erdos821
