import Submission.Basic

/-!
# Additive-Tree Euler-Product Sieve Bounds for Erdős Problem 821

This module combines the `4 ^ t`-free additive-error Buchstab tree induction with the
`hma₁`-free Euler-product smooth multiplier bound.
-/

open Nat Filter

namespace Erdos821

/-- Pointwise `hma₁`-free Euler-product Remainder-Truncated Selberg upper bound at node `u`:
without any lower bound `h_step` on `RHS u y₀` and without `(b + 1)` in `h_quad`, if
`1327104 * B * R_u * M₁ ≤ (a₂ + 2) ^ 2` and `8 * B ≤ 2 ^ (a₂ / 9)`, then
`(B : ℝ) * (u : ℝ) * ∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card ≤ (x : ℝ) / 2`. -/
theorem sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free
    {m a₁ a₂ b B R_u M₁ u : ℕ}
    (hP₁ :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ (R_u : ℝ))
    (h_quad : 1327104 * B * R_u * M₁ ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * B ≤ 2 ^ (a₂ / 9)) :
    let x := 2 ^ (2 * m + 1)
    let w := 2 ^ (2 * m + 1 - b)
    let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
    (B : ℝ) * (u : ℝ) *
      (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
      (x : ℝ) / 2 := by
  intro x w K
  let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
  have hP₁_le : ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ) := hP₁
  let j := a₂ / 9
  let z := 2 ^ (2 * j)
  have hja₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.div_le_self a₂ 9)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have h_mono_nat :
      (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) ≤
        ∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.card_le_card (roughMultiplierSieveSet_subset_of_le_w hw_pos)
  have h_mono_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        ∑ k ∈ K, ((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card : ℝ) := by
    exact_mod_cast h_mono_nat
  have h_sel1 :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card : ℝ)) ≤
        4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
          (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
        2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ)) :=
    sum_roughMultiplierSieveSet_one_mul_le_euler_selberg
      (x := x) hu_pos Nat.one_le_two_pow hu_rough hja₂ (le_rfl : 2 ^ (2 * j) ≤ z)
  have h_sel := h_mono_real.trans h_sel1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hu_real_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hj_nat : a₂ + 2 ≤ 9 * (j + 2) := by dsimp [j]; omega
  have hj_sq_nat : (a₂ + 2) ^ 2 ≤ 81 * (j + 2) ^ 2 := by
    calc
      (a₂ + 2) ^ 2 ≤ (9 * (j + 2)) ^ 2 := Nat.pow_le_pow_left hj_nat 2
      _ = 81 * (j + 2) ^ 2 := by ring
  have hj_sq_real : ((a₂ : ℝ) + 2) ^ 2 ≤ 81 * ((j : ℝ) + 2) ^ 2 := by
    exact_mod_cast hj_sq_nat
  have hj2_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
  have h_quad_real :
      1327104 * (B : ℝ) * (R_u : ℝ) * (M₁ : ℝ) ≤ ((a₂ : ℝ) + 2) ^ 2 := by
    exact_mod_cast h_quad
  have h_quad_u :
      1327104 * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 * ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤
        81 * ((j : ℝ) + 2) ^ 2 := by
    calc
      1327104 * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 * ((P₁ : ℝ) / (P₁.totient : ℝ))
        ≤ 1327104 * (B : ℝ) * (R_u : ℝ) * (M₁ : ℝ) := by
          refine mul_le_mul ?_ hP₁_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hR_u (by positivity)
      _ ≤ ((a₂ : ℝ) + 2) ^ 2 := h_quad_real
      _ ≤ 81 * ((j : ℝ) + 2) ^ 2 := hj_sq_real
  have h_u_main :
      (B : ℝ) * (u : ℝ) *
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
          (x : ℝ) / ((j : ℝ) + 2) ^ 2) ≤ (x : ℝ) / 4 := by
    have h_rewrite :
        (B : ℝ) * (u : ℝ) *
          (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
            (x : ℝ) / ((j : ℝ) + 2) ^ 2) =
        (4096 * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 *
          ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ)) / ((j : ℝ) + 2) ^ 2 := by
      ring
    rw [h_rewrite, div_le_div_iff₀ hj2_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_quad_u hx_pos.le
    linarith
  have h_u_err :
      (B : ℝ) * (u : ℝ) *
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) ≤ (x : ℝ) / 4 := by
    have ha₂_pos : (0 : ℝ) < ((2 ^ a₂ : ℕ) : ℝ) := by positivity
    have h_cancel :
        (B : ℝ) * (u : ℝ) *
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) =
        (2 * (B : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / ((2 ^ a₂ : ℕ) : ℝ) := by
      field_simp [hu_real_pos.ne', ha₂_pos.ne']
    rw [h_cancel, div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_pow_nat : 8 * B * z ^ 4 ≤ 2 ^ a₂ := by
      calc
        8 * B * z ^ 4
          ≤ 2 ^ (a₂ / 9) * (2 ^ (2 * (a₂ / 9))) ^ 4 :=
            Nat.mul_le_mul_right _ h_tail
        _ = 2 ^ (9 * (a₂ / 9)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a₂ 9)
    have h_pow_real : 8 * (B : ℝ) * (z : ℝ) ^ 4 ≤ ((2 ^ a₂ : ℕ) : ℝ) := by
      exact_mod_cast h_pow_nat
    have h_mul := mul_le_mul_of_nonneg_right h_pow_real hx_pos.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left h_sel (by positivity : (0 : ℝ) ≤ (B : ℝ) * (u : ℝ))
  linarith [h1, h_u_main, h_u_err]

/-- `4 ^ t`-free and `(b + 1)`-free Additive-Error Euler-Product Buchstab Tree Induction:
tracks the additive remainder error `(x : ℝ) / 2` across all nodes `u` of the Buchstab tree
using `sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free`, eliminating BOTH `4 ^ t`
in front of `G` and `(b + 1)` in `h_quad` while reducing `(72 * d) ^ t` to `(18 * d + 1) ^ t`! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_trunc_euler_free
    (t : ℕ) {m a₁ a₂ b y₀ d B R_u M₁ u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂) (hb_le : b ≤ 2 * m + 1)
    (hd_pos : 1 ≤ d)
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ 18 * (d : ℝ))
    (hP₁ :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ (R_u : ℝ))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad :
      1327104 * ((18 * d + 1) ^ t * B) * (4 ^ t * R_u) * M₁ ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * B) ≤ 2 ^ (a₂ / 9)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing y₀ B R_u u with
  | zero =>
    simp only [zero_mul, pow_zero, mul_one] at h_reach ⊢
    rw [roughCofactorMultiplierSieveSum_eq_of_le hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_cross : 2 ^ b ≤ u
    · rw [← roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_cross hxz hu_smooth]
      exact Nat.le_add_right _ _
    · let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let RHS := fun u' y' => ∑ k ∈ K, (roughMultiplierSieveSet x 0 y' (k * u')).card
      let G := fun u' y' => roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y'
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have hB' : 1 ≤ (18 * d + 1) * B := Nat.mul_pos (by omega) hB
      have h_pow_pos : 1 ≤ (18 * d + 1) ^ t := Nat.one_le_pow _ _ (by omega)
      have h4_pos : 1 ≤ 4 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      have hB'_le : (18 * d + 1) * B ≤ (18 * d + 1) ^ (t + 1) * B := by
        rw [_root_.pow_succ']
        exact Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ h_pow_pos)
      have hR_le : R_u ≤ 4 ^ (t + 1) * R_u := Nat.le_mul_of_pos_left R_u h4_pos
      have h_quad₀ : 1327104 * ((18 * d + 1) * B) * R_u * M₁ ≤ (a₂ + 2) ^ 2 := by
        refine (Nat.mul_le_mul_right M₁ ?_).trans h_quad
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 1327104 hB'_le) hR_le
      have h_tail₀ : 8 * ((18 * d + 1) * B) ≤ 2 ^ (a₂ / 9) :=
        (Nat.mul_le_mul_left 8 hB'_le).trans h_tail
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          hP₁ hB' hu_pos hu_rough hR_u h_quad₀ h_tail₀
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                ((x : ℝ) / ((18 * (d : ℝ) + 1))) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero,
            hp_prime.primeFactors, Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors]
          exact Finset.union_subset hu_smooth (Finset.singleton_subset_iff.mpr hp_up₂)
        have hR_up : (((u * p : ℕ) : ℝ) / (((u * p).totient : ℕ) : ℝ)) ^ 2 ≤ ((4 * R_u : ℕ) : ℝ) :=
          div_totient_mul_prime_sq_le hu_pos hp_prime hR_u
        have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
        have hp1_le : p - 1 ≤ 2 ^ a₂ := by
          have hp_le₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
          omega
        have h_reach' : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
          calc
            2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
            _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by
                rw [add_comm t 1, add_mul, one_mul, pow_add, mul_assoc]
            _ ≤ (u * p) * 2 ^ (t * a₁) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
        have h_pow_B : (18 * d + 1) ^ t * ((18 * d + 1) * B) = (18 * d + 1) ^ (t + 1) * B := by
          rw [_root_.pow_succ']
          ring
        have h_pow_R : 4 ^ t * (4 * R_u) = 4 ^ (t + 1) * R_u := by
          rw [_root_.pow_succ']
          ring
        have h_quad' :
            1327104 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) * (4 ^ t * (4 * R_u)) * M₁ ≤
              (a₂ + 2) ^ 2 := by
          rw [h_pow_B, h_pow_R]
          exact h_quad
        have h_tail' : 8 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) ≤ 2 ^ (a₂ / 9) := by
          rw [h_pow_B]
          exact h_tail
        have h_ih_nat := ih hp1_ge hp1_le hB' hup_pos hup_odd hup_rough hup_smooth hR_up
          h_reach' h_quad' h_tail'
        have h_ih_real :
            2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) +
                (x : ℝ) := by
          exact_mod_cast h_ih_nat
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
        have h_div_pos : (0 : ℝ) < (18 * (d : ℝ) + 1) * (p : ℝ) := mul_pos hd1_pos hp_pos
        have h_diff :
            2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
              (x : ℝ) := by
          linarith
        have h_div_le := div_le_div_of_nonneg_right h_diff h_div_pos.le
        have h_factor :
            (2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
              ((18 * (d : ℝ) + 1) * (p : ℝ)) =
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
          field_simp [hd1_pos.ne', hp_pos.ne']
        have h_rhs_eq :
            (x : ℝ) / ((18 * (d : ℝ) + 1) * (p : ℝ)) =
              ((x : ℝ) / (18 * (d : ℝ) + 1)) * ((1 : ℝ) / (p : ℝ)) := by
          rw [mul_one_div, div_div]
        linarith [h_div_le, h_factor, h_rhs_eq]
      have h_sub_sdiff : P_sdiff ⊆ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁) :=
        Finset.sdiff_subset_sdiff le_rfl (primesUpTo_mono hy₀_ge)
      have h_inv_sdiff : (∑ p ∈ P_sdiff, (1 : ℝ) / (p : ℝ)) ≤ 18 * (d : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            ((x : ℝ) / (18 * (d : ℝ) + 1)) * (∑ p ∈ P_sdiff, (1 : ℝ) / (p : ℝ)) ≤
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
          calc
            ((x : ℝ) / (18 * (d : ℝ) + 1)) * (∑ p ∈ P_sdiff, (1 : ℝ) / (p : ℝ))
              ≤ ((x : ℝ) / (18 * (d : ℝ) + 1)) * (18 * (d : ℝ)) :=
                mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity)
            _ = ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by ring
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hd1_pos]
        have h_cast : (((18 * d + 1) * B : ℕ) : ℝ) = (18 * (d : ℝ) + 1) * (B : ℝ) := by
          push_cast
          ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_sum_frac :
          (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) +
            ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) = (x : ℝ) := by
        have hd1_ne : (18 * (d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hd1_ne]
        ring
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div, h_sum_frac]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `4 ^ t`-free and `(b + 1)`-free Remainder-Truncated Buchstab Tree theorem for
`roughCofactorShiftedPrimes`: combines `sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_trunc_euler_free`
with `div_totient_prod_primesUpTo_two_pow_le`, eliminating `4 ^ t` in front of
`(roughCofactorShiftedPrimes ...).card` (replacing `6 * (m + 1) * 4 ^ t` by `12 * (m + 1)`),
reducing `(72 * d) ^ t` to `(18 * d + 1) ^ t`, and replacing `b + 1` in `h_quad` by `3 ^ (36 * (l₁ + 1))`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free
    (t : ℕ) {m a₁ a₂ b d l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_mul_of_le_two_pow_mul ha₂_d
  have hP₁ := div_totient_prod_primesUpTo_two_pow_le hal₁
  have hR_one : (((1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ)) ^ 2 ≤ ((1 : ℕ) : ℝ) := by norm_num
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (t * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) h_reach
  have h_quad_one :
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * (4 ^ t * 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2 := by
    simpa only [mul_one] using h_quad
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_trunc_euler_free
      t ha₁ le_rfl hy₁₂ hb_le hd_pos h_inv hP₁ hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) hR_one h_reach_pow h_quad_one h_tail
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `4 ^ t`-free and `(b + 1)`-free Remainder-Truncated Buchstab Tree theorem for
`smoothShiftedPrimes`: eliminates `4 ^ t` in front of `(smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card`,
reduces `(72 * d) ^ t` to `(18 * d + 1) ^ t`, and replaces `2 * m + 1 - a₂ + 1` in `h_quad`
by `3 ^ (36 * (l₁ + 1))`! -/
theorem smoothShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free
    (t : ℕ) {m a₁ a₂ d l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free
      t hm ha₁ ha₁₂ hb_le hd_pos ha₂_d hal₁ h_reach h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free`
combined with `exists_totient_fiber_gt_of_roughCofactorShiftedPrimes_linear_k`. -/
theorem exists_totient_fiber_gt_of_additive_tree_trunc_euler_free
    (t : ℕ) {m a₁ a₂ b d l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free
      t hm ha₁ ha₁₂ hb_le hd_pos ha₂_d hal₁ h_reach h_quad h_tail
  have h_pos : 0 < 12 * (m + 1) := by omega
  have h_card :
      (((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1) ≤
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card :=
    Nat.le_of_mul_le_mul_left (h_pigeonhole.trans h_rc) h_pos
  have ha₂_ge5 : 5 ≤ a₂ := by
    have : 8 * 42 ≤ 2 ^ (a₂ / 9) := by
      calc
        8 * 42 ≤ 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) := by
          have : 1 ≤ (18 * d + 1) ^ t := Nat.one_le_pow t (18 * d + 1) (by omega)
          nlinarith
        _ ≤ 2 ^ (a₂ / 9) := h_tail
    by_contra h_lt
    have h_div0 : a₂ / 9 = 0 := by omega
    rw [h_div0] at this
    omega
  have hk_ge1 : 1 ≤ k := by
    dsimp [k]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hsq : a₂ ^ 2 + 2 ≤ 2 ^ a₂ := sq_add_two_le_two_pow ha₂_ge5
    nlinarith
  have hPk : (primesUpTo (2 ^ a₂)).card ≤ k := card_primesUpTo_two_pow_le_div a₂
  have haw : 2 ^ a₂ ≤ 2 ^ (2 * m + 1 - b) := Nat.pow_le_pow_right (by decide) ha₂_w
  exact exists_totient_fiber_gt_of_roughCofactorShiftedPrimes_linear_k
    hk_ge1 hPk (by omega : 1 ≤ 2 * m + 2) haw h_card

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free`. -/
theorem exists_totient_fiber_gt_of_smooth_additive_tree_trunc_euler_free
    (t : ℕ) {m a₁ a₂ d l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂) (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_additive_tree_trunc_euler_free
      t hm ha₁ ha₁₂ hd_pos ha₂_d hal₁ h_reach h_quad h_tail
  have h_pos : 0 < 12 * (m + 1) := by omega
  have h_card :
      (1 + k) * (3 * (2 * m + 3) * m₀ + 1) ≤
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card :=
    Nat.le_of_mul_le_mul_left (h_pigeonhole.trans h_sm) h_pos
  have ha₂_ge5 : 5 ≤ a₂ := by
    have : 8 * 42 ≤ 2 ^ (a₂ / 9) := by
      calc
        8 * 42 ≤ 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) := by
          have : 1 ≤ (18 * d + 1) ^ t := Nat.one_le_pow t (18 * d + 1) (by omega)
          nlinarith
        _ ≤ 2 ^ (a₂ / 9) := h_tail
    by_contra h_lt
    have h_div0 : a₂ / 9 = 0 := by omega
    rw [h_div0] at this
    omega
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

/-- Smooth-filtered 2-residue Selberg upper bound on `roughMultiplierSieveSet x w y k`
at arbitrary harmonic level `M` (`1 ≤ M`, `M * M ≤ z`, WITHOUT requiring `M ≤ y`):
retains the `y`-smooth harmonic sum `∑ m ∈ Finset.Icc 1 M with m.primeFactors ⊆ primesUpTo y, 1 / m`
in the denominator so that one copy can directly cancel the `y₁`-smooth multiplier sum! -/
theorem card_roughMultiplierSieveSet_le_smooth_harmonic_selberg
    {x w y k M z : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) (hM : 1 ≤ M) (hMz : M * M ≤ z) :
    ((roughMultiplierSieveSet x w y k).card : ℝ) ≤
      4 * (k : ℝ) * (x : ℝ) /
        ((k.totient : ℝ) ^ 2 *
          (∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y),
            (1 : ℝ) / (m : ℝ)) ^ 2) +
        2 * (z : ℝ) ^ 4 := by
  have hz : 1 ≤ z := le_trans (by nlinarith) hMz
  let F : Finset ℕ := primesUpTo y \ (2 * k).primeFactors
  have hF_primes : ∀ r ∈ F, r.Prime := fun r hr =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
  let P : ℕ := ∏ r ∈ F, r
  have hP_pos : 0 < P := Finset.prod_pos fun r hr => (hF_primes r hr).pos
  have hP_sq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      fun r hr => (hF_primes r hr).squarefree
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hF_primes _ hp) (hF_primes _ hq)).mpr hpq
  have hP_pf : P.primeFactors = F := Nat.primeFactors_prod hF_primes
  have h2k_ne : 2 * k ≠ 0 := by omega
  have hP_odd : Nat.Coprime 2 P := by
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have h2_mem : 2 ∈ P.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hP_pos.ne'⟩
    rw [hP_pf] at h2_mem
    exact (Finset.mem_sdiff.mp h2_mem).2
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 k, h2k_ne⟩)
  have hcop_2k : Nat.Coprime (2 * k) P := by
    rw [← Nat.disjoint_primeFactors h2k_ne hP_pos.ne', hP_pf]
    exact Finset.disjoint_left.mpr fun r hr₁ hr₂ => (Finset.mem_sdiff.mp hr₂).2 hr₁
  have hP_smooth : P.primeFactors ⊆ primesUpTo y := by
    rw [hP_pf]
    exact Finset.sdiff_subset
  have h_sub :
      roughMultiplierSieveSet x w y k ⊆
        {u ∈ Finset.Icc 2 (x / k) |
          Disjoint u.primeFactors (primesUpTo y) ∧ (2 * k * u + 1).Prime} := by
    intro u hu
    unfold roughMultiplierSieveSet at hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    exact ⟨⟨by omega, hu.1.2⟩, hu.2⟩
  have h_card :
      ((roughMultiplierSieveSet x w y k).card : ℝ) ≤
        (({u ∈ Finset.Icc 2 (x / k) |
          Disjoint u.primeFactors (primesUpTo y) ∧ (2 * k * u + 1).Prime}.card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_le_card h_sub
  have h_sel := h_card.trans
    (card_Icc_filter_disjoint_and_prime_two_mul_add_one_le_twoResidueSelbergBoundingSum
      (x := x) hk hP_pos hP_sq hP_odd hcop_2k hP_smooth hz)
  refine le_trans h_sel (add_le_add ?_ le_rfl)
  let S_y := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y)
  have h_sdiff_harm :
      (((2 * k).totient : ℝ) / ((2 * k : ℕ) : ℝ)) *
        (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ P.primeFactors),
          (1 : ℝ) / (m : ℝ) := by
    have h_raw := mul_sum_Icc_primeFactors_subset_inv_le_sdiff M (primesUpTo y)
      (show 0 < 2 * k by omega)
    rw [hP_pf]
    exact h_raw
  have hk_tot_le : (k.totient : ℝ) ≤ ((2 * k).totient : ℝ) := by
    have h_dvd : k.totient ∣ (2 * k).totient := Nat.totient_dvd_of_dvd (dvd_mul_left k 2)
    have h_pos : 0 < (2 * k).totient := Nat.totient_pos.mpr (by omega)
    exact_mod_cast Nat.le_of_dvd h_pos h_dvd
  have h_harm_nonneg : 0 ≤ ∑ m ∈ S_y, (1 : ℝ) / (m : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h_k_harm :
      ((k.totient : ℝ) / (2 * (k : ℝ))) *
        (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ P.primeFactors),
          (1 : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h_sdiff_harm
    refine mul_le_mul_of_nonneg_right ?_ h_harm_nonneg
    have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [h2k_cast]
    exact div_le_div_of_nonneg_right hk_tot_le (by positivity)
  have h_sq_bound :
      ((k.totient : ℝ) ^ 2 * (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ^ 2) /
        (4 * (k : ℝ) ^ 2) ≤
        twoResidueSelbergBoundingSum P z := by
    have h_lhs_eq :
        ((k.totient : ℝ) ^ 2 * (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ^ 2) /
          (4 * (k : ℝ) ^ 2) =
          (((k.totient : ℝ) / (2 * (k : ℝ))) *
            (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ))) ^ 2 := by ring
    rw [h_lhs_eq]
    refine le_trans ?_
      (sq_sum_Icc_primeFactors_subset_inv_le_twoResidueSelbergBoundingSum hP_pos hP_odd hMz)
    exact pow_le_pow_left₀ (by positivity) h_k_harm 2
  have h1_mem : 1 ∈ S_y := by
    dsimp [S_y]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM⟩, by simp⟩
  have h_harm_pos : 0 < ∑ m ∈ S_y, (1 : ℝ) / (m : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (fun _ _ => by positivity) h1_mem
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_tot_pos : (0 : ℝ) < (k.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hk
  have h_lhs_pos :
      0 < ((k.totient : ℝ) ^ 2 * (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ^ 2) /
        (4 * (k : ℝ) ^ 2) := by positivity
  have hS_pos : 0 < twoResidueSelbergBoundingSum P z :=
    lt_of_lt_of_le zero_lt_one (one_le_twoResidueSelbergBoundingSum hP_pos hz)
  have h_div_le : ((x / k : ℕ) : ℝ) ≤ (x : ℝ) / (k : ℝ) := Nat.cast_div_le
  calc
    ((x / k : ℕ) : ℝ) / twoResidueSelbergBoundingSum P z
      ≤ ((x : ℝ) / (k : ℝ)) /
          (((k.totient : ℝ) ^ 2 * (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ^ 2) /
            (4 * (k : ℝ) ^ 2)) := by
        refine (div_le_div_of_nonneg_right h_div_le hS_pos.le).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) h_lhs_pos h_sq_bound
    _ = 4 * (k : ℝ) * (x : ℝ) /
          ((k.totient : ℝ) ^ 2 * (∑ m ∈ S_y, (1 : ℝ) / (m : ℝ)) ^ 2) := by
        field_simp [hk_pos.ne', hk_tot_pos.ne', h_harm_pos.ne']

/-- Direct Smooth-Harmonic-Cancellation Selberg Bound at node `u`:
when `min (x / (u * w)) (x / (u * y₂)) ≤ M`, `2 ^ j ≤ M`, `2 ^ j ≤ y₂`, `y₁ ≤ y₂`, and `M * M ≤ z`,
one copy of the `y₂`-smooth harmonic sum up to `M` in the 2-residue Selberg denominator cancels the
`y₁`-smooth multiplier harmonic sum in the numerator IDENTICALLY with ratio `≤ 1` (eliminating BOTH
`b + 1` AND `P₁ / P₁.totient ≤ 3 ^ (36 * (l₁ + 1))` without Mertens' third theorem!), while the
second copy gives `(j + 2) / 2`! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_harmonic_cancel_selberg
    {x w y₁ y₂ u j M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hy₁₂ : y₁ ≤ y₂)
    (hu_rough : Disjoint u.primeFactors (primesUpTo y₁))
    (hjy₂ : 2 ^ j ≤ y₂) (hjM : 2 ^ j ≤ M) (hMz : M * M ≤ z)
    (hK_le_M : min (x / (u * w)) (x / (u * y₂)) ≤ M) :
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) +
        2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
  have hy₂_pos : 1 ≤ y₂ := Nat.one_le_two_pow.trans hjy₂
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow.trans hjM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo y₁)
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let S₁ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₁)
  have h_eq_nat := sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := y₁) hu hw hy₂_pos
  have h_eq_real :
      (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
        ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) =
      ∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ) := by
    exact_mod_cast h_eq_nat
  rw [h_eq_real]
  have h1_mem_S₁ : 1 ∈ S₁ := by
    dsimp [S₁]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM_pos⟩, by simp⟩
  have hS₁_pos : 0 < ∑ m ∈ S₁, (1 : ℝ) / (m : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (fun _ _ => by positivity) h1_mem_S₁
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hS₁_le_S₂ : (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    dsimp [S₁, S₂] at hm ⊢
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.trans (primesUpTo_mono hy₁₂)⟩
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
      (((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) ≤
        (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul h_dyadic_le_S₂ hS₁_le_S₂ hS₁_pos.le (by positivity)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_term :
      (∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
        ∑ k ∈ K_min,
          ((8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
              (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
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
          ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ))) ≤
          ((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_prod_S₂ hku_tot_pos.le
    have h_lhs_denom_pos :
        0 < ((k * u).totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ))) := by positivity
    calc
      4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
          (((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2)
        ≤ 4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
            (((k * u).totient : ℝ) ^ 2 *
              ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) h_lhs_denom_pos h_denom_le
      _ = (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) := by
          rw [h_tot]
          push_cast
          field_simp [hk_tot_pos.ne', hu_tot_pos.ne', hj_pos.ne', hS₁_pos.ne']
          ring
  refine le_trans h_term ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have h_sub_K : K_min ⊆ S₁ := by
      intro m hm
      dsimp [K_min, S₁] at hm ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1, hm.1.2.trans hK_le_M⟩, hm.2⟩
    have h_sum_K_le :
        (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤
          256 * ∑ m ∈ S₁, (1 : ℝ) / (m : ℝ) := by
      refine (sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv (primesUpTo y₁) K).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub_K (fun _ _ _ => by positivity))
        (by positivity)
    calc
      (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
          (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
          (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2)
        ≤ (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
            (256 * ∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_K_le (by positivity)
      _ = 2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) := by
          field_simp [hj_pos.ne', hS₁_pos.ne']
          ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h_card_nat : K_min.card ≤ x / (u * w) := by
      have h1 : K_min.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact h1.trans (min_le_left _ _)
    have h_card_real : (K_min.card : ℝ) ≤ (x : ℝ) / ((u : ℝ) * (w : ℝ)) := by
      have h1 : (K_min.card : ℝ) ≤ ((x / (u * w) : ℕ) : ℝ) := by exact_mod_cast h_card_nat
      have h2 : ((x / (u * w) : ℕ) : ℝ) ≤ (x : ℝ) / ((u * w : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h2
      exact h1.trans h2
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((x : ℝ) / ((u : ℝ) * (w : ℝ))) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by ring

/-- Bilinear Smooth-Harmonic Factorization Inequality:
for any `y₁ ≤ y₂` and `K * L ≤ M`, the multiplication map `(m₁, u') ↦ m₁ * u'` injects
`S₁(K) × U'(L)` into `S₂(M)`, where `S₁(K)` is the set of `y₁`-smooth integers in `[1, K]`,
`U'(L)` is the set of `y₁`-rough, `y₂`-smooth integers in `[1, L]`, and `S₂(M)` is the set of
`y₂`-smooth integers in `[1, M]`. Consequently, the product of their harmonic sums is bounded
above by the `y₂`-smooth harmonic sum on `S₂(M)`. -/
theorem mul_sum_smooth_rough_inv_le_sum_smooth_inv
    {y₁ y₂ K L M : ℕ} (hy₁₂ : y₁ ≤ y₂) (hKL : K * L ≤ M) :
    let S₁ := (Finset.Icc 1 K).filter (fun m₁ => m₁.primeFactors ⊆ primesUpTo y₁)
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
    (∑ m₁ ∈ S₁, (1 : ℝ) / (m₁ : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ≤
      ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
  intro S₁ U' S₂
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have h_inj : ∀ p₁ ∈ S₁ ×ˢ U', ∀ p₂ ∈ S₁ ×ˢ U',
      (fun p : ℕ × ℕ => p.1 * p.2) p₁ = (fun p : ℕ × ℕ => p.1 * p.2) p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h_eq
    dsimp at h_eq
    rcases Finset.mem_product.mp hp₁ with ⟨hm₁, hu₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hm₂, hu₂⟩
    rcases Finset.mem_filter.mp hm₁ with ⟨hm₁_icc, hm₁_sm⟩
    rcases Finset.mem_filter.mp hm₂ with ⟨hm₂_icc, hm₂_sm⟩
    rcases Finset.mem_filter.mp hu₁ with ⟨hu₁_icc, hu₁_disj, _⟩
    rcases Finset.mem_filter.mp hu₂ with ⟨hu₂_icc, hu₂_disj, _⟩
    have hm₁_pos : 1 ≤ p₁.1 := (Finset.mem_Icc.mp hm₁_icc).1
    have hm₂_pos : 1 ≤ p₂.1 := (Finset.mem_Icc.mp hm₂_icc).1
    have hu₁_pos : 1 ≤ p₁.2 := (Finset.mem_Icc.mp hu₁_icc).1
    have hu₂_pos : 1 ≤ p₂.2 := (Finset.mem_Icc.mp hu₂_icc).1
    have h_rc₁ : roughCofactor y₁ (p₁.1 * p₁.2) = p₁.2 := by
      rw [roughCofactor_eq_iff_dvd_and_primeFactors_div_subset (by positivity) hu₁_disj]
      refine ⟨dvd_mul_left p₁.2 p₁.1, ?_⟩
      rw [Nat.mul_div_cancel _ (by omega)]
      exact hm₁_sm
    have h_rc₂ : roughCofactor y₁ (p₂.1 * p₂.2) = p₂.2 := by
      rw [roughCofactor_eq_iff_dvd_and_primeFactors_div_subset (by positivity) hu₂_disj]
      refine ⟨dvd_mul_left p₂.2 p₂.1, ?_⟩
      rw [Nat.mul_div_cancel _ (by omega)]
      exact hm₂_sm
    have hu_eq : p₁.2 = p₂.2 := by
      rw [← h_rc₁, ← h_rc₂, h_eq]
    have hm_eq : p₁.1 = p₂.1 := by
      rw [hu_eq] at h_eq
      exact Nat.eq_of_mul_eq_mul_right (by omega) h_eq
    exact Prod.ext hm_eq hu_eq
  have h_sub : (S₁ ×ˢ U').image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ S₂ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨m₁, u'⟩, h_mem, rfl⟩
    rcases Finset.mem_product.mp h_mem with ⟨hm₁, hu'⟩
    rcases Finset.mem_filter.mp hm₁ with ⟨hm₁_icc, hm₁_sm⟩
    rcases Finset.mem_filter.mp hu' with ⟨hu'_icc, _, hu'_sm⟩
    rcases Finset.mem_Icc.mp hm₁_icc with ⟨hm₁_ge, hm₁_le⟩
    rcases Finset.mem_Icc.mp hu'_icc with ⟨hu'_ge, hu'_le⟩
    dsimp [S₂]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hm₁_ge hu'_ge, (Nat.mul_le_mul hm₁_le hu'_le).trans hKL⟩, ?_⟩
    rw [Nat.primeFactors_mul (by omega) (by omega)]
    exact Finset.union_subset (hm₁_sm.trans (primesUpTo_mono hy₁₂)) hu'_sm
  have h_sum_eq :
      (∑ x ∈ S₁ ×ˢ U', (1 : ℝ) / (x.1 : ℝ) * ((1 : ℝ) / (x.2 : ℝ))) =
        ∑ m ∈ (S₁ ×ˢ U').image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_image h_inj]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [h_sum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)

/-- Double Bilinear Smooth-Harmonic-Cancellation Selberg Bound at node `u`:
when `2 ^ j ≤ y₁`, `2 ^ j * L ≤ M`, `min (x / (u * w)) (x / (u * y₂)) * L ≤ M`, and `M * M ≤ z`,
BOTH copies of `∑ m ∈ S₂(M), 1 / m` in the 2-residue Selberg denominator factor bilinearly over
`U'(L)`, so Copy 1 cancels `∑ m₁ ∈ S₁(K), 1 / m₁` identically while BOTH Copy 1 and Copy 2 retain
`∑ u' ∈ U'(L), 1 / u'`, putting `(∑ u' ∈ U'(L), 1 / u') ^ 2` in the denominator! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_bilinear_harmonic_cancel_selberg
    {x w y₁ y₂ u j L M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hL : 1 ≤ L) (hy₁₂ : y₁ ≤ y₂)
    (hu_rough : Disjoint u.primeFactors (primesUpTo y₁))
    (hjy₁ : 2 ^ j ≤ y₁) (hjLM : 2 ^ j * L ≤ M) (hMz : M * M ≤ z)
    (hKL_le_M : min (x / (u * w)) (x / (u * y₂)) * L ≤ M) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
        (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) +
        2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
  intro U'
  have hy₁_pos : 1 ≤ y₁ := Nat.one_le_two_pow.trans hjy₁
  have hy₂_pos : 1 ≤ y₂ := hy₁_pos.trans hy₁₂
  have hM_pos : 1 ≤ M := (Nat.mul_pos Nat.one_le_two_pow hL).trans_le hjLM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo y₁)
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let S₁_K := (Finset.Icc 1 (max K 1)).filter (fun m => m.primeFactors ⊆ primesUpTo y₁)
  let S₁_j := (Finset.Icc 1 (2 ^ j)).filter (fun m => m.primeFactors ⊆ primesUpTo y₁)
  have h_eq_nat := sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := y₁) hu hw hy₂_pos
  have h_eq_real :
      (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
        ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) =
      ∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ) := by
    exact_mod_cast h_eq_nat
  rw [h_eq_real]
  have h1_mem_S₁K : 1 ∈ S₁_K := by
    dsimp [S₁_K]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, le_max_right K 1⟩, by simp⟩
  have hS₁K_pos : 0 < ∑ m ∈ S₁_K, (1 : ℝ) / (m : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (fun _ _ => by positivity) h1_mem_S₁K
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hmaxKL : max K 1 * L ≤ M := by
    rcases le_total K 1 with hK1 | h1K
    · rw [max_eq_right hK1, one_mul]
      exact (Nat.le_mul_of_pos_left L Nat.one_le_two_pow).trans hjLM
    · rw [max_eq_left h1K]
      exact hKL_le_M
  have h_copy1 :
      (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ≤
        ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) :=
    mul_sum_smooth_rough_inv_le_sum_smooth_inv hy₁₂ hmaxKL
  have h_dyadic_sub : Finset.Icc 1 (2 ^ j) ⊆ S₁_j := by
    intro m hm
    dsimp [S₁_j]
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
    refine ⟨⟨hm1, hmj⟩, ?_⟩
    intro p hp
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨hp_prime.pos, (hpm.trans hmj).trans hjy₁⟩, hp_prime⟩
  have h_dyadic_le_S₁j : ((j : ℝ) + 2) / 2 ≤ ∑ m₁ ∈ S₁_j, (1 : ℝ) / (m₁ : ℝ) := by
    have h1 : ((j : ℝ) + 2) / 2 = 1 + (j : ℝ) / 2 := by ring
    rw [h1]
    exact (le_sum_Icc_two_pow_inv j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h_dyadic_sub (fun _ _ _ => by positivity))
  have h_copy2 :
      (((j : ℝ) + 2) / 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ≤
        ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    refine (mul_le_mul_of_nonneg_right h_dyadic_le_S₁j hU'_pos.le).trans ?_
    exact mul_sum_smooth_rough_inv_le_sum_smooth_inv hy₁₂ hjLM
  have h_prod_S₂ :
      ((((j : ℝ) + 2) / 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
        (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) ≤
        (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    have h_lhs :
        (((j : ℝ) + 2) / 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
          (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 =
        ((((j : ℝ) + 2) / 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) *
          ((∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by ring
    rw [h_lhs, sq]
    exact mul_le_mul h_copy2 h_copy1 (by positivity) (by positivity)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_term :
      (∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
        ∑ k ∈ K_min,
          ((8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
              (((j : ℝ) + 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
                (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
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
          ((((j : ℝ) + 2) / 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
            (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) ≤
          ((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_prod_S₂ hku_tot_pos.le
    have h_lhs_denom_pos :
        0 < ((k * u).totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
            (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) := by positivity
    calc
      4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
          (((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2)
        ≤ 4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
            (((k * u).totient : ℝ) ^ 2 *
              ((((j : ℝ) + 2) / 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
                (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) h_lhs_denom_pos h_denom_le
      _ = (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
              (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) := by
          rw [h_tot]
          push_cast
          field_simp [hk_tot_pos.ne', hu_tot_pos.ne', hj_pos.ne', hS₁K_pos.ne', hU'_pos.ne']
          ring
  refine le_trans h_term ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have h_sub_K : K_min ⊆ S₁_K := by
      intro m hm
      dsimp [K_min, S₁_K] at hm ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1, hm.1.2.trans (le_max_left K 1)⟩, hm.2⟩
    have h_sum_K_le :
        (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤
          256 * ∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ) := by
      refine (sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv (primesUpTo y₁) K).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub_K (fun _ _ _ => by positivity))
        (by positivity)
    calc
      (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
          (((j : ℝ) + 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
            (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
          (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2)
        ≤ (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) *
              (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (256 * ∑ m₁ ∈ S₁_K, (1 : ℝ) / (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_K_le (by positivity)
      _ = 2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) := by
          field_simp [hj_pos.ne', hS₁K_pos.ne', hU'_pos.ne']
          ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h_card_nat : K_min.card ≤ x / (u * w) := by
      have h1 : K_min.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact h1.trans (min_le_left _ _)
    have h_card_real : (K_min.card : ℝ) ≤ (x : ℝ) / ((u : ℝ) * (w : ℝ)) := by
      have h1 : (K_min.card : ℝ) ≤ ((x / (u * w) : ℕ) : ℝ) := by exact_mod_cast h_card_nat
      have h2 : ((x / (u * w) : ℕ) : ℝ) ≤ (x : ℝ) / ((u * w : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h2
      exact h1.trans h2
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((x : ℝ) / ((u : ℝ) * (w : ℝ))) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by ring

/-- `u`-Summed Double Bilinear Smooth-Harmonic-Cancellation Selberg Bound:
summing `sum_roughMultiplierSieveSet_w_mul_le_bilinear_harmonic_cancel_selberg` over any subset
`U_sub ⊆ U'(L)` cancels the first copy of `∑ u' ∈ U'(L), 1 / u'` against
`∑ u ∈ U'(L), u / φ(u) ^ 2 ≤ 256 * ∑ u' ∈ U'(L), 1 / u'`, while the second copy of
`∑ u' ∈ U'(L), 1 / u'` remains in the denominator alongside `(j + 2)`! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_u_summed_bilinear_harmonic_cancel_selberg
    {x w y₁ y₂ j L M z : ℕ} (hw : 1 ≤ w) (hL : 1 ≤ L) (hy₁₂ : y₁ ≤ y₂)
    (hjy₁ : 2 ^ j ≤ y₁) (hjLM : 2 ^ j * L ≤ M) (hMz : M * M ≤ z)
    (hKL_le_M : min (x / w) (x / y₂) * L ≤ M)
    {U_sub : Finset ℕ}
    (hU_sub : U_sub ⊆ (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ u ∈ U_sub,
      ∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
        ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      524288 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) +
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
  intro U'
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_step :
      (∑ u ∈ U_sub,
        ∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
          ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      ∑ u ∈ U',
        (2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
          (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) +
          2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) := by
    refine (Finset.sum_le_sum fun u hu => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ => by positivity))
    have hu_mem : u ∈ U' := hU_sub hu
    rcases Finset.mem_filter.mp hu_mem with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_min_u : min (x / (u * w)) (x / (u * y₂)) * L ≤ M := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu1) (by omega)
      have h_uy : x / (u * y₂) ≤ x / y₂ := by
        rcases Nat.eq_zero_or_pos y₂ with rfl | hy₂_pos
        · simp
        · exact Nat.div_le_div_left (Nat.le_mul_of_pos_left y₂ hu1) hy₂_pos
      exact (Nat.mul_le_mul_right L (min_le_min h_uw h_uy)).trans hKL_le_M
    exact sum_roughMultiplierSieveSet_w_mul_le_bilinear_harmonic_cancel_selberg
      hu1 hw hL hy₁₂ hu_rough hjy₁ hjLM hMz h_min_u
  refine h_step.trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have h_U'_eq :
        U' = (Finset.Icc 1 L).filter
          (fun u' => u'.primeFactors ⊆ primesUpTo y₂ \ primesUpTo y₁) := by
      ext u'
      dsimp [U']
      rw [Finset.mem_filter, Finset.mem_filter, Finset.subset_sdiff]
      tauto
    have h_sum_u :
        (∑ u ∈ U', (u : ℝ) / (u.totient : ℝ) ^ 2) ≤
          256 * ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
      have h_raw := sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv
        (primesUpTo y₂ \ primesUpTo y₁) L
      rw [← h_U'_eq] at h_raw
      exact h_raw
    have h_factor :
        (∑ u ∈ U',
          2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) =
        (2048 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
          (∑ u ∈ U', (u : ℝ) / (u.totient : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [h_factor]
    calc
      (2048 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
          (∑ u ∈ U', (u : ℝ) / (u.totient : ℝ) ^ 2)
        ≤ (2048 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (256 * ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_u (by positivity)
      _ = 524288 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by
          field_simp [hj_pos.ne', hU'_pos.ne']
          ring
  · apply le_of_eq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring

/-- Large Smooth Divisor Principle:
for any `y`-smooth `d ≥ x / y` (with `2 ≤ y`), 100% of odd primes `q ≤ 2 * x + 1` satisfying
`2 * d ∣ q - 1` have cofactor `m = (q - 1) / (2 * d) ≤ y` automatically `y`-smooth, and therefore
belong to `smoothShiftedPrimes y (2 * x)`! -/
theorem mem_smoothShiftedPrimes_of_mul_dvd_sub_one
    {x y d q : ℕ} (hy : 2 ≤ y) (hd_pos : 1 ≤ d)
    (hd_smooth : d.primeFactors ⊆ primesUpTo y)
    (h_div_le : x / d ≤ y)
    (hq_prime : q.Prime) (hq_le : q ≤ 2 * x + 1)
    (h_dvd : 2 * d ∣ q - 1) :
    q ∈ smoothShiftedPrimes y (2 * x) := by
  have h2d_pos : 0 < 2 * d := by omega
  have hq_ge : 2 * d + 1 ≤ q := by
    have h_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
    have h_le := Nat.le_of_dvd h_pos h_dvd
    omega
  obtain ⟨m, hm_eq_symm⟩ := h_dvd
  have hm_eq : 2 * d * m = q - 1 := hm_eq_symm.symm
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, mul_zero] at hm_eq
      omega
    · exact hm_pos
  have hm_le_div : m ≤ x / d := by
    rw [Nat.le_div_iff_mul_le hd_pos]
    have h_2md : 2 * (m * d) ≤ 2 * x := by
      rw [mul_comm m d, ← mul_assoc, hm_eq]
      omega
    omega
  have hm_le_y : m ≤ y := hm_le_div.trans h_div_le
  have hm_smooth : m.primeFactors ⊆ primesUpTo y := by
    intro p hp
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨hp_prime.pos, hpm.trans hm_le_y⟩, hp_prime⟩
  unfold smoothShiftedPrimes
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, hq_le⟩, hq_prime, ?_⟩
  have h2d_ne : 2 * d ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  rw [← hm_eq, Nat.primeFactors_mul h2d_ne hm_ne,
      Nat.primeFactors_mul (by decide) hd_ne, Nat.prime_two.primeFactors]
  refine Finset.union_subset (Finset.union_subset ?_ hd_smooth) hm_smooth
  rw [Finset.singleton_subset_iff]
  unfold primesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hy⟩, Nat.prime_two⟩

/-- Pre-Sieved Progression Large Prime Factor Theorem:
if every prime `p ≤ z₀` divides `2 * d`, `d` is `y`-smooth (`2 ≤ y`), and `1 ≤ m ≤ y`, then
every prime factor `q` of `2 * d * m + 1` satisfying `2 * d * m + 1 < q * (z₀ + 1)` equals
`2 * d * m + 1` itself and belongs to `smoothShiftedPrimes y (2 * d * m)`! -/
theorem eq_and_mem_smoothShiftedPrimes_of_prime_dvd_two_mul_add_one
    {y z₀ d m q : ℕ} (hy : 2 ≤ y) (hd_pos : 1 ≤ d) (_hm_pos : 1 ≤ m) (hm_le : m ≤ y)
    (hd_smooth : d.primeFactors ⊆ primesUpTo y)
    (hd_z₀ : ∀ p ∈ primesUpTo z₀, p ∣ 2 * d)
    (hq_prime : q.Prime) (hq_dvd : q ∣ 2 * d * m + 1)
    (hq_gt : 2 * d * m + 1 < q * (z₀ + 1)) :
    q = 2 * d * m + 1 ∧ q ∈ smoothShiftedPrimes y (2 * d * m) := by
  obtain ⟨r, hqr_symm⟩ := hq_dvd
  have hqr : q * r = 2 * d * m + 1 := hqr_symm.symm
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0, mul_zero] at hqr
      omega
    · exact hr_pos
  have hr_le : r ≤ z₀ := by
    have h_lt : q * r < q * (z₀ + 1) := by linarith
    have h_lt' : r < z₀ + 1 := Nat.lt_of_mul_lt_mul_left h_lt
    omega
  have hr_eq1 : r = 1 := by
    by_contra hr_ne1
    have hp_prime : r.minFac.Prime := Nat.minFac_prime hr_ne1
    have hp_dvd_r : r.minFac ∣ r := Nat.minFac_dvd r
    have hp_le_r : r.minFac ≤ r := Nat.le_of_dvd hr_pos hp_dvd_r
    have hp_up : r.minFac ∈ primesUpTo z₀ := by
      unfold primesUpTo
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.pos, hp_le_r.trans hr_le⟩, hp_prime⟩
    have hp_dvd_2d : r.minFac ∣ 2 * d := hd_z₀ r.minFac hp_up
    have hp_dvd_2dm : r.minFac ∣ 2 * d * m := dvd_mul_of_dvd_left hp_dvd_2d m
    have hp_dvd_q_r : r.minFac ∣ 2 * d * m + 1 := by
      rw [← hqr]
      exact dvd_mul_of_dvd_right hp_dvd_r q
    have hp_dvd_1 : r.minFac ∣ 1 := (Nat.dvd_add_right hp_dvd_2dm).mp hp_dvd_q_r
    exact Nat.Prime.not_dvd_one hp_prime hp_dvd_1
  have hq_eq : q = 2 * d * m + 1 := by
    rw [hr_eq1, mul_one] at hqr
    exact hqr
  refine ⟨hq_eq, ?_⟩
  have h_assoc : 2 * d * m = 2 * (d * m) := by ring
  rw [h_assoc]
  refine mem_smoothShiftedPrimes_of_mul_dvd_sub_one (x := d * m) hy hd_pos hd_smooth ?_ hq_prime (by omega) ?_
  · rw [Nat.mul_div_cancel_left m hd_pos]
    exact hm_le
  · rw [hq_eq, Nat.add_sub_cancel]
    exact dvd_mul_right (2 * d) m

/-- Helper: `∏ k ∈ Finset.Icc 1 n, k = n!`. -/
lemma prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, k = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_eq : Finset.Icc 1 (n + 1) = Finset.Icc 1 n ∪ {n + 1} := by
      ext x
      rw [Finset.mem_Icc, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega
    have h_disj : Disjoint (Finset.Icc 1 n) {n + 1} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
      omega
    rw [h_eq, Finset.prod_union h_disj, Finset.prod_singleton, ih, Nat.factorial_succ, mul_comm]

/-- Universal Legendre–Sylvester–Chebyshev Valuation Bound in Arithmetic Progressions:
for ANY `d : ℕ`, `M ≥ 1`, and prime `p`, choosing `m* ∈ [1, M]` to maximize
`(d * m + 1).factorization p` implies `p ^ ((d * m + 1).factorization p) ∣ |m - m*|` for all
`m ≠ m*`, so `(∏ m ∈ Finset.Icc 1 M, (d * m + 1)).factorization p ≤ (d * m* + 1).factorization p + (M!).factorization p`
and hence `p ^ ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).factorization p) ≤ (d * M + 1) * p ^ ((M!).factorization p)`. -/
theorem pow_factorization_prod_mul_add_one_le_mul_pow_factorization_factorial
    {d M p : ℕ} (hM : 1 ≤ M) (hp : p.Prime) :
    p ^ ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).factorization p) ≤
      (d * M + 1) * p ^ ((M.factorial).factorization p) := by
  have h_nonempty : (Finset.Icc 1 M).Nonempty := Finset.nonempty_Icc.mpr hM
  obtain ⟨m₀, hm₀, hm₀_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 M) (fun m => (d * m + 1).factorization p) h_nonempty
  rcases Finset.mem_Icc.mp hm₀ with ⟨hm₀_ge, hm₀_le⟩
  have h_ne_zero : ∀ m ∈ Finset.Icc 1 M, d * m + 1 ≠ 0 := fun _ _ => by omega
  have h_fac_prod :
      (∏ m ∈ Finset.Icc 1 M, (d * m + 1)).factorization p =
        ∑ m ∈ Finset.Icc 1 M, (d * m + 1).factorization p := by
    rw [Nat.factorization_prod h_ne_zero, Finsupp.finsetSum_apply]
  have h_part1 :
      Finset.Icc 1 M = Finset.Ico 1 m₀ ∪ Finset.Icc m₀ M := by
    ext x
    rw [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h_disj1 : Disjoint (Finset.Ico 1 m₀) (Finset.Icc m₀ M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  have h_part2 :
      Finset.Icc m₀ M = {m₀} ∪ Finset.Ioc m₀ M := by
    ext x
    rw [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have h_disj2 : Disjoint ({m₀} : Finset ℕ) (Finset.Ioc m₀ M) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Ioc]
    omega
  have h_sum_split :
      (∑ m ∈ Finset.Icc 1 M, (d * m + 1).factorization p) =
        (d * m₀ + 1).factorization p +
          (∑ m ∈ Finset.Ico 1 m₀, (d * m + 1).factorization p) +
          (∑ m ∈ Finset.Ioc m₀ M, (d * m + 1).factorization p) := by
    rw [h_part1, Finset.sum_union h_disj1, h_part2, Finset.sum_union h_disj2, Finset.sum_singleton]
    ring
  have h_left_le :
      (∑ m ∈ Finset.Ico 1 m₀, (d * m + 1).factorization p) ≤
        ((m₀ - 1).factorial).factorization p := by
    have h_step :
        (∑ m ∈ Finset.Ico 1 m₀, (d * m + 1).factorization p) ≤
          ∑ m ∈ Finset.Ico 1 m₀, (m₀ - m).factorization p := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have hm_icc : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
      have h_le_max : (d * m + 1).factorization p ≤ (d * m₀ + 1).factorization p :=
        hm₀_max m hm_icc
      let e := (d * m + 1).factorization p
      have hd₁ : p ^ e ∣ d * m + 1 := Nat.ordProj_dvd (d * m + 1) p
      have hd₂ : p ^ e ∣ d * m₀ + 1 :=
        dvd_trans (Nat.pow_dvd_pow p h_le_max) (Nat.ordProj_dvd (d * m₀ + 1) p)
      have h_dvd_sub : p ^ e ∣ m₀ - m :=
        pow_dvd_sub_of_dvd_mul_add_one hp (by omega) hd₁ hd₂
      exact ( hp.pow_dvd_iff_le_factorization (by omega) ).mp h_dvd_sub
    have h_bij :
        (∑ m ∈ Finset.Ico 1 m₀, (m₀ - m).factorization p) =
          ∑ k ∈ Finset.Icc 1 (m₀ - 1), k.factorization p := by
      refine Finset.sum_nbij' (fun m => m₀ - m) (fun k => m₀ - k) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico]
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      · intro m _
        rfl
    have h_fac_eq :
        (∑ k ∈ Finset.Icc 1 (m₀ - 1), k.factorization p) =
          ((m₀ - 1).factorial).factorization p := by
      rw [← prod_Icc_one_eq_factorial (m₀ - 1),
          Nat.factorization_prod (fun k hk => by rw [Finset.mem_Icc] at hk; omega),
          Finsupp.finsetSum_apply]
    exact h_step.trans (by rw [h_bij, h_fac_eq])
  have h_right_le :
      (∑ m ∈ Finset.Ioc m₀ M, (d * m + 1).factorization p) ≤
        ((M - m₀).factorial).factorization p := by
    have h_step :
        (∑ m ∈ Finset.Ioc m₀ M, (d * m + 1).factorization p) ≤
          ∑ m ∈ Finset.Ioc m₀ M, (m - m₀).factorization p := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Ioc] at hm
      have hm_icc : m ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
      have h_le_max : (d * m + 1).factorization p ≤ (d * m₀ + 1).factorization p :=
        hm₀_max m hm_icc
      let e := (d * m + 1).factorization p
      have hd₁ : p ^ e ∣ d * m₀ + 1 :=
        dvd_trans (Nat.pow_dvd_pow p h_le_max) (Nat.ordProj_dvd (d * m₀ + 1) p)
      have hd₂ : p ^ e ∣ d * m + 1 := Nat.ordProj_dvd (d * m + 1) p
      have h_dvd_sub : p ^ e ∣ m - m₀ :=
        pow_dvd_sub_of_dvd_mul_add_one hp (by omega) hd₁ hd₂
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp h_dvd_sub
    have h_bij :
        (∑ m ∈ Finset.Ioc m₀ M, (m - m₀).factorization p) =
          ∑ k ∈ Finset.Icc 1 (M - m₀), k.factorization p := by
      refine Finset.sum_nbij' (fun m => m - m₀) (fun k => k + m₀) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ioc]
        omega
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      · intro m _
        rfl
    have h_fac_eq :
        (∑ k ∈ Finset.Icc 1 (M - m₀), k.factorization p) =
          ((M - m₀).factorial).factorization p := by
      rw [← prod_Icc_one_eq_factorial (M - m₀),
          Nat.factorization_prod (fun k hk => by rw [Finset.mem_Icc] at hk; omega),
          Finsupp.finsetSum_apply]
    exact h_step.trans (by rw [h_bij, h_fac_eq])
  have h_fac_dvd :
      (m₀ - 1).factorial * (M - m₀).factorial ∣ M.factorial := by
    have h1 : (m₀ - 1).factorial * (M - m₀).factorial ∣ ((m₀ - 1) + (M - m₀)).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add (m₀ - 1) (M - m₀)
    have h2 : (m₀ - 1) + (M - m₀) ≤ M := by omega
    exact dvd_trans h1 (Nat.factorial_dvd_factorial h2)
  have h_fac_sum_le :
      ((m₀ - 1).factorial).factorization p + ((M - m₀).factorial).factorization p ≤
        (M.factorial).factorization p := by
    have h_mul_fac :
        ((m₀ - 1).factorial).factorization p + ((M - m₀).factorial).factorization p =
          ((m₀ - 1).factorial * (M - m₀).factorial).factorization p := by
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
          Finsupp.add_apply]
    rw [h_mul_fac]
    exact (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero M)).mpr h_fac_dvd p
  have h_tot_exp :
      (∏ m ∈ Finset.Icc 1 M, (d * m + 1)).factorization p ≤
        (d * m₀ + 1).factorization p + (M.factorial).factorization p := by
    rw [h_fac_prod, h_sum_split]
    omega
  have h_pm₀_le : p ^ ((d * m₀ + 1).factorization p) ≤ d * M + 1 := by
    have h1 : p ^ ((d * m₀ + 1).factorization p) ≤ d * m₀ + 1 :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (d * m₀ + 1) p)
    have h2 : d * m₀ + 1 ≤ d * M + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left d hm₀_le) 1
    exact h1.trans h2
  calc
    p ^ ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).factorization p)
      ≤ p ^ ((d * m₀ + 1).factorization p + (M.factorial).factorization p) :=
        Nat.pow_le_pow_right hp.pos h_tot_exp
    _ = p ^ ((d * m₀ + 1).factorization p) * p ^ ((M.factorial).factorization p) :=
        pow_add p _ _
    _ ≤ (d * M + 1) * p ^ ((M.factorial).factorization p) :=
        Nat.mul_le_mul_right _ h_pm₀_le

/-- Universal Sylvester–Chebyshev–Nagell Prime Factor Bound in Arithmetic Progressions:
for ANY `d ≥ 1` and `M ≥ 1` (without requiring `∏ p ≤ M, p ∣ d`), cancelling `M!` proves
`d ^ M ≤ (d * M + 1) ^ (∏ m ∈ Finset.Icc 1 M, (d * m + 1)).primeFactors.card`! -/
theorem pow_le_pow_card_primeFactors_prod_mul_add_one
    {d M : ℕ} (_hd : 1 ≤ d) (hM : 1 ≤ M) :
    d ^ M ≤ (d * M + 1) ^ (∏ m ∈ Finset.Icc 1 M, (d * m + 1)).primeFactors.card := by
  let P_M := ∏ m ∈ Finset.Icc 1 M, (d * m + 1)
  have hP_pos : 0 < P_M := Finset.prod_pos fun m _ => by omega
  have hP_eq :
      ∏ p ∈ P_M.primeFactors, p ^ (P_M.factorization p) = P_M :=
    Nat.prod_factorization_pow_eq_self hP_pos.ne'
  have h_prod_le :
      P_M ≤ (d * M + 1) ^ P_M.primeFactors.card * M.factorial := by
    calc
      P_M = ∏ p ∈ P_M.primeFactors, p ^ (P_M.factorization p) := hP_eq.symm
      _ ≤ ∏ p ∈ P_M.primeFactors, ((d * M + 1) * p ^ ((M.factorial).factorization p)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        exact pow_factorization_prod_mul_add_one_le_mul_pow_factorization_factorial
          hM (Nat.prime_of_mem_primeFactors hp)
      _ = (∏ _p ∈ P_M.primeFactors, (d * M + 1)) *
            (∏ p ∈ P_M.primeFactors, p ^ ((M.factorial).factorization p)) :=
        Finset.prod_mul_distrib
      _ ≤ (d * M + 1) ^ P_M.primeFactors.card * M.factorial := by
        rw [Finset.prod_const]
        refine Nat.mul_le_mul_left _ ?_
        have h_sub_inter :
            (∏ p ∈ P_M.primeFactors, p ^ ((M.factorial).factorization p)) =
              ∏ p ∈ P_M.primeFactors ∩ (M.factorial).primeFactors,
                p ^ ((M.factorial).factorization p) := by
          rw [← Finset.prod_inter_mul_prod_sdiff P_M.primeFactors (M.factorial).primeFactors]
          suffices h_one :
              (∏ p ∈ P_M.primeFactors \ (M.factorial).primeFactors,
                p ^ ((M.factorial).factorization p)) = 1 by
            rw [h_one, mul_one]
          refine Finset.prod_eq_one fun p hp => ?_
          have hp_not : p ∉ (M.factorial).primeFactors := (Finset.mem_sdiff.mp hp).2
          rw [Finsupp.notMem_support_iff.mp hp_not, pow_zero]
        rw [h_sub_inter]
        exact (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
          (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)).trans_eq
          (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero M))
  have h_lower : d ^ M * M.factorial ≤ P_M := by
    calc
      d ^ M * M.factorial
        = (∏ _m ∈ Finset.Icc 1 M, d) * (∏ m ∈ Finset.Icc 1 M, m) := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, prod_Icc_one_eq_factorial]
      _ = ∏ m ∈ Finset.Icc 1 M, (d * m) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ m ∈ Finset.Icc 1 M, (d * m + 1) :=
          Finset.prod_le_prod' fun m _ => Nat.le_succ (d * m)
  have h_comb : d ^ M * M.factorial ≤ (d * M + 1) ^ P_M.primeFactors.card * M.factorial :=
    h_lower.trans h_prod_le
  exact Nat.le_of_mul_le_mul_right h_comb (Nat.factorial_pos M)

/-- Smooth-Part Factorial Bound for Arithmetic Progression Products:
for any `d ≥ 1` and `M ≥ 1`, the `M`-smooth part of `∏ m ∈ Finset.Icc 1 M, (d * m + 1)` is bounded by
`(d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * M!`. -/
theorem smoothPart_prod_mul_add_one_le_pow_mul_factorial
    {d M : ℕ} (_hd : 1 ≤ d) (hM : 1 ≤ M) :
    smoothPart M (∏ m ∈ Finset.Icc 1 M, (d * m + 1)) ≤
      (d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * M.factorial := by
  let P_M := ∏ m ∈ Finset.Icc 1 M, (d * m + 1)
  let Q := P_M.primeFactors ∩ primesUpTo M
  have hQ_sub : Q ⊆ primesUpTo M \ d.primeFactors := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp_pf, hp_up⟩
    rw [Finset.mem_sdiff]
    refine ⟨hp_up, ?_⟩
    intro hp_d
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd_PM : p ∣ P_M := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_d
    exact not_dvd_of_prime_dvd_prod_mul_add_one hp_prime hp_dvd_PM hp_dvd_d
  have hQ_card : Q.card ≤ (primesUpTo M \ d.primeFactors).card :=
    Finset.card_le_card hQ_sub
  calc
    smoothPart M P_M
      = ∏ p ∈ Q, p ^ (P_M.factorization p) := rfl
    _ ≤ ∏ p ∈ Q, ((d * M + 1) * p ^ ((M.factorial).factorization p)) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      exact pow_factorization_prod_mul_add_one_le_mul_pow_factorization_factorial hM hp_prime
    _ = (∏ _p ∈ Q, (d * M + 1)) * (∏ p ∈ Q, p ^ ((M.factorial).factorization p)) :=
      Finset.prod_mul_distrib
    _ ≤ (d * M + 1) ^ Q.card * M.factorial := by
      rw [Finset.prod_const]
      refine Nat.mul_le_mul_left _ ?_
      have h_sub_inter :
          (∏ p ∈ Q, p ^ ((M.factorial).factorization p)) =
            ∏ p ∈ Q ∩ (M.factorial).primeFactors, p ^ ((M.factorial).factorization p) := by
        rw [← Finset.prod_inter_mul_prod_sdiff Q (M.factorial).primeFactors]
        suffices h_one :
            (∏ p ∈ Q \ (M.factorial).primeFactors, p ^ ((M.factorial).factorization p)) = 1 by
          rw [h_one, mul_one]
        refine Finset.prod_eq_one fun p hp => ?_
        have hp_not : p ∉ (M.factorial).primeFactors := (Finset.mem_sdiff.mp hp).2
        rw [Finsupp.notMem_support_iff.mp hp_not, pow_zero]
      rw [h_sub_inter]
      exact (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
        (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)).trans_eq
        (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero M))
    _ ≤ (d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * M.factorial :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hQ_card)

/-- Rough-Cofactor Lower Bound for Arithmetic Progression Products via `M!` Cancellation:
for any `d ≥ 1` and `M ≥ 1`, cancelling `M!` between `∏ m ∈ Finset.Icc 1 M, (d * m + 1) ≥ d ^ M * M!`
and `smoothPart_prod_mul_add_one_le_pow_mul_factorial` proves
`d ^ M ≤ (d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * roughCofactor M (∏ m ∈ Finset.Icc 1 M, (d * m + 1))`! -/
theorem pow_le_pow_mul_roughCofactor_prod_mul_add_one
    {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    d ^ M ≤
      (d * M + 1) ^ (primesUpTo M \ d.primeFactors).card *
        roughCofactor M (∏ m ∈ Finset.Icc 1 M, (d * m + 1)) := by
  let P_M := ∏ m ∈ Finset.Icc 1 M, (d * m + 1)
  have hP_pos : 0 < P_M := Finset.prod_pos fun m _ => by omega
  have h_lower : d ^ M * M.factorial ≤ P_M := by
    calc
      d ^ M * M.factorial
        = (∏ _m ∈ Finset.Icc 1 M, d) * (∏ m ∈ Finset.Icc 1 M, m) := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, prod_Icc_one_eq_factorial]
      _ = ∏ m ∈ Finset.Icc 1 M, (d * m) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ m ∈ Finset.Icc 1 M, (d * m + 1) :=
          Finset.prod_le_prod' fun m _ => Nat.le_succ (d * m)
  have h_sp_rc : smoothPart M P_M * roughCofactor M P_M = P_M :=
    smoothPart_mul_roughCofactor M hP_pos.ne'
  have h_sp_le := smoothPart_prod_mul_add_one_le_pow_mul_factorial hd hM
  have h_comb :
      d ^ M * M.factorial ≤
        ((d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * roughCofactor M P_M) *
          M.factorial := by
    calc
      d ^ M * M.factorial ≤ P_M := h_lower
      _ = smoothPart M P_M * roughCofactor M P_M := h_sp_rc.symm
      _ ≤ ((d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * M.factorial) *
            roughCofactor M P_M :=
          Nat.mul_le_mul_right _ h_sp_le
      _ = ((d * M + 1) ^ (primesUpTo M \ d.primeFactors).card * roughCofactor M P_M) *
            M.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h_comb (Nat.factorial_pos M)

/-- Single-Term Valuation Upper Bound on `roughCofactor M (∏ m ∈ Finset.Icc 1 M, (d * m + 1))`:
since every prime `p > M` dividing `∏ m ∈ Finset.Icc 1 M, (d * m + 1)` divides a unique progression
term `d * m₀ + 1` (`m₀ ∈ Finset.Icc 1 M`), its prime power is at most `d * M + 1`, so
`roughCofactor M (∏ m ∈ Finset.Icc 1 M, (d * m + 1)) ≤ (d * M + 1) ^ ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).primeFactors \ primesUpTo M).card`. -/
theorem roughCofactor_prod_mul_add_one_le_pow_card_sdiff (d M : ℕ) :
    roughCofactor M (∏ m ∈ Finset.Icc 1 M, (d * m + 1)) ≤
      (d * M + 1) ^
        ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).primeFactors \ primesUpTo M).card := by
  let P_M := ∏ m ∈ Finset.Icc 1 M, (d * m + 1)
  let R := P_M.primeFactors \ primesUpTo M
  calc
    roughCofactor M P_M
      = ∏ p ∈ R, p ^ (P_M.factorization p) := rfl
    _ ≤ ∏ _p ∈ R, (d * M + 1) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      rcases Finset.mem_sdiff.mp hp with ⟨hp_pf, hp_not_up⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hp_dvd : p ∣ P_M := Nat.dvd_of_mem_primeFactors hp_pf
      have hM_lt_p : M < p := by
        by_contra h_le
        apply hp_not_up
        unfold primesUpTo
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
      obtain ⟨_, _, _, _, h_pow_le⟩ :=
        exists_mem_Icc_factorization_prod_mul_add_one_eq hp_prime hM_lt_p hp_dvd
      exact h_pow_le
    _ = (d * M + 1) ^ R.card := Finset.prod_const (d * M + 1)

/-- Large-Prime Cofactor Criterion in Arithmetic Progressions:
for any `m ∈ Finset.Icc 1 M` and any prime `p > M` dividing `d * m + 1`, the quotient
`r = (d * m + 1) / p` satisfies `1 ≤ r < d`; consequently, if `d * m + 1` has no prime factors
`≤ d - 1`, then `p = d * m + 1`! -/
theorem eq_mul_add_one_of_prime_dvd_of_lt_of_disjoint
    {d M m p : ℕ} (hm : m ∈ Finset.Icc 1 M) (_hp : p.Prime) (hM_lt_p : M < p)
    (hp_dvd : p ∣ d * m + 1)
    (h_disj : Disjoint (d * m + 1).primeFactors (primesUpTo (d - 1))) :
    p = d * m + 1 := by
  have hm_le : m ≤ M := (Finset.mem_Icc.mp hm).2
  obtain ⟨r, hqr_symm⟩ := hp_dvd
  have hqr : p * r = d * m + 1 := hqr_symm.symm
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0, mul_zero] at hqr
      omega
    · exact hr_pos
  have hr_eq1 : r = 1 := by
    by_contra hr_ne1
    have hr_ge2 : 2 ≤ r := by omega
    have h1 : p * r ≤ d * M + 1 := by
      rw [hqr]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left d hm_le) 1
    have h2 : (M + 1) * r ≤ p * r := Nat.mul_le_mul_right r hM_lt_p
    have h_r_lt_d : r < d := by
      by_contra h_d_le_r
      have hd_le_r : d ≤ r := Nat.le_of_not_lt h_d_le_r
      have h3 : (M + 1) * d ≤ (M + 1) * r := Nat.mul_le_mul_left (M + 1) hd_le_r
      nlinarith
    have hq_prime : r.minFac.Prime := Nat.minFac_prime hr_ne1
    have hq_dvd_r : r.minFac ∣ r := Nat.minFac_dvd r
    have hq_le_r : r.minFac ≤ r := Nat.le_of_dvd hr_pos hq_dvd_r
    have hq_dvd_dm : r.minFac ∣ d * m + 1 := by
      rw [← hqr]
      exact dvd_mul_of_dvd_right hq_dvd_r p
    have hq_pf : r.minFac ∈ (d * m + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_dm, by omega⟩
    have hq_up : r.minFac ∈ primesUpTo (d - 1) := by
      unfold primesUpTo
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq_prime.pos, by omega⟩, hq_prime⟩
    exact Finset.disjoint_left.mp h_disj hq_pf hq_up
  rw [hr_eq1, mul_one] at hqr
  exact hqr

/-- Combined Smooth/Rough Prime-Factor Exponent Bound in Arithmetic Progressions:
for any `d ≥ 1` and `M ≥ 1`,
`d ^ M ≤ (d * M + 1) ^ ((primesUpTo M \ d.primeFactors).card + ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).primeFactors \ primesUpTo M).card)`. -/
theorem pow_le_pow_add_card_sdiff_prod_mul_add_one
    {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    d ^ M ≤
      (d * M + 1) ^
        ((primesUpTo M \ d.primeFactors).card +
          ((∏ m ∈ Finset.Icc 1 M, (d * m + 1)).primeFactors \ primesUpTo M).card) := by
  rw [pow_add]
  refine (pow_le_pow_mul_roughCofactor_prod_mul_add_one hd hM).trans ?_
  exact Nat.mul_le_mul_left _ (roughCofactor_prod_mul_add_one_le_pow_card_sdiff d M)

/-- Special case `d = 2` of `pow_le_pow_add_card_sdiff_prod_mul_add_one` and
`eq_mul_add_one_of_prime_dvd_of_lt_of_disjoint`:
since `primesUpTo (2 - 1) = ∅`, every prime `p > M` dividing `∏ m ∈ Finset.Icc 1 M, (2 * m + 1)`
equals `2 * m + 1 ≤ 2 * M + 1` for some `m ∈ [1, M]`, recovering Chebyshev's bound
`2 ^ M ≤ (2 * M + 1) ^ (primesUpTo (2 * M + 1)).card` directly from the progression theorem! -/
theorem two_pow_le_pow_card_primesUpTo_of_prod_two_mul_add_one
    {M : ℕ} (hM : 1 ≤ M) :
    2 ^ M ≤ (2 * M + 1) ^ (primesUpTo (2 * M + 1)).card := by
  have h_gen := pow_le_pow_add_card_sdiff_prod_mul_add_one (by decide : 1 ≤ 2) hM
  refine h_gen.trans (Nat.pow_le_pow_right (by omega) ?_)
  let P_M := ∏ m ∈ Finset.Icc 1 M, (2 * m + 1)
  have h_sub1 : primesUpTo M \ (2 : ℕ).primeFactors ⊆ primesUpTo M := Finset.sdiff_subset
  have h_sub2 : P_M.primeFactors \ primesUpTo M ⊆ primesUpTo (2 * M + 1) \ primesUpTo M := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hp_pf, hp_not_M⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd : p ∣ P_M := Nat.dvd_of_mem_primeFactors hp_pf
    obtain ⟨m, hm, hp_dvd_m⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
    have hM_lt_p : M < p := by
      by_contra h_le
      apply hp_not_M
      unfold primesUpTo
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
    have h_disj : Disjoint (2 * m + 1).primeFactors (primesUpTo (2 - 1)) := by
      rw [Finset.disjoint_right]
      intro q hq_up _
      unfold primesUpTo at hq_up
      rw [Finset.mem_filter, Finset.mem_Icc] at hq_up
      have := hq_up.2.two_le
      omega
    have hp_eq := eq_mul_add_one_of_prime_dvd_of_lt_of_disjoint hm hp_prime hM_lt_p hp_dvd_m h_disj
    have hm_le : m ≤ M := (Finset.mem_Icc.mp hm).2
    rw [Finset.mem_sdiff]
    refine ⟨?_, hp_not_M⟩
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.pos, by omega⟩, hp_prime⟩
  have h_disj_u : Disjoint (primesUpTo M) (primesUpTo (2 * M + 1) \ primesUpTo M) :=
    Finset.disjoint_sdiff
  have h_union_sub :
      primesUpTo M ∪ (primesUpTo (2 * M + 1) \ primesUpTo M) ⊆ primesUpTo (2 * M + 1) :=
    Finset.union_subset (primesUpTo_mono (by omega)) Finset.sdiff_subset
  calc
    (primesUpTo M \ (2 : ℕ).primeFactors).card + (P_M.primeFactors \ primesUpTo M).card
      ≤ (primesUpTo M).card + (primesUpTo (2 * M + 1) \ primesUpTo M).card :=
        Nat.add_le_add (Finset.card_le_card h_sub1) (Finset.card_le_card h_sub2)
    _ = (primesUpTo M ∪ (primesUpTo (2 * M + 1) \ primesUpTo M)).card :=
        (Finset.card_union_of_disjoint h_disj_u).symm
    _ ≤ (primesUpTo (2 * M + 1)).card := Finset.card_le_card h_union_sub

/-- Arbitrary-Threshold Smooth-Part Factorial Bound for Arithmetic Progression Products:
for any `d, M, Y : ℕ` with `1 ≤ M`, the `Y`-smooth part of `∏ m ∈ Finset.Icc 1 M, (d * m + 1)`
is bounded by `(d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * M!`. -/
theorem smoothPart_y_prod_mul_add_one_le_pow_mul_factorial
    {d M Y : ℕ} (hM : 1 ≤ M) :
    smoothPart Y (∏ m ∈ Finset.Icc 1 M, (d * m + 1)) ≤
      (d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * M.factorial := by
  let P_M := ∏ m ∈ Finset.Icc 1 M, (d * m + 1)
  let Q := P_M.primeFactors ∩ primesUpTo Y
  have hQ_sub : Q ⊆ primesUpTo Y \ d.primeFactors := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hp_pf, hp_up⟩
    rw [Finset.mem_sdiff]
    refine ⟨hp_up, ?_⟩
    intro hp_d
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd_PM : p ∣ P_M := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_d
    exact not_dvd_of_prime_dvd_prod_mul_add_one hp_prime hp_dvd_PM hp_dvd_d
  have hQ_card : Q.card ≤ (primesUpTo Y \ d.primeFactors).card :=
    Finset.card_le_card hQ_sub
  calc
    smoothPart Y P_M
      = ∏ p ∈ Q, p ^ (P_M.factorization p) := rfl
    _ ≤ ∏ p ∈ Q, ((d * M + 1) * p ^ ((M.factorial).factorization p)) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      exact pow_factorization_prod_mul_add_one_le_mul_pow_factorization_factorial hM hp_prime
    _ = (∏ _p ∈ Q, (d * M + 1)) * (∏ p ∈ Q, p ^ ((M.factorial).factorization p)) :=
      Finset.prod_mul_distrib
    _ ≤ (d * M + 1) ^ Q.card * M.factorial := by
      rw [Finset.prod_const]
      refine Nat.mul_le_mul_left _ ?_
      have h_sub_inter :
          (∏ p ∈ Q, p ^ ((M.factorial).factorization p)) =
            ∏ p ∈ Q ∩ (M.factorial).primeFactors, p ^ ((M.factorial).factorization p) := by
        rw [← Finset.prod_inter_mul_prod_sdiff Q (M.factorial).primeFactors]
        suffices h_one :
            (∏ p ∈ Q \ (M.factorial).primeFactors, p ^ ((M.factorial).factorization p)) = 1 by
          rw [h_one, mul_one]
        refine Finset.prod_eq_one fun p hp => ?_
        have hp_not : p ∉ (M.factorial).primeFactors := (Finset.mem_sdiff.mp hp).2
        rw [Finsupp.notMem_support_iff.mp hp_not, pow_zero]
      rw [h_sub_inter]
      exact (Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
        (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)).trans_eq
        (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero M))
    _ ≤ (d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * M.factorial :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hQ_card)

/-- Arbitrary-Threshold Rough-Cofactor Lower Bound for Arithmetic Progression Products:
for any `d, M, Y : ℕ` with `1 ≤ M`, cancelling `M!` proves
`d ^ M ≤ (d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * roughCofactor Y (∏ m ∈ Finset.Icc 1 M, (d * m + 1))`. -/
theorem pow_le_pow_mul_roughCofactor_y_prod_mul_add_one
    {d M Y : ℕ} (hM : 1 ≤ M) :
    d ^ M ≤
      (d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card *
        roughCofactor Y (∏ m ∈ Finset.Icc 1 M, (d * m + 1)) := by
  let P_M := ∏ m ∈ Finset.Icc 1 M, (d * m + 1)
  have hP_pos : 0 < P_M := Finset.prod_pos fun m _ => by omega
  have h_lower : d ^ M * M.factorial ≤ P_M := by
    calc
      d ^ M * M.factorial
        = (∏ _m ∈ Finset.Icc 1 M, d) * (∏ m ∈ Finset.Icc 1 M, m) := by
          rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, prod_Icc_one_eq_factorial]
      _ = ∏ m ∈ Finset.Icc 1 M, (d * m) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ m ∈ Finset.Icc 1 M, (d * m + 1) :=
          Finset.prod_le_prod' fun m _ => Nat.le_succ (d * m)
  have h_sp_rc : smoothPart Y P_M * roughCofactor Y P_M = P_M :=
    smoothPart_mul_roughCofactor Y hP_pos.ne'
  have h_sp_le := smoothPart_y_prod_mul_add_one_le_pow_mul_factorial (d := d) (Y := Y) hM
  have h_comb :
      d ^ M * M.factorial ≤
        ((d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * roughCofactor Y P_M) *
          M.factorial := by
    calc
      d ^ M * M.factorial ≤ P_M := h_lower
      _ = smoothPart Y P_M * roughCofactor Y P_M := h_sp_rc.symm
      _ ≤ ((d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * M.factorial) *
            roughCofactor Y P_M :=
          Nat.mul_le_mul_right _ h_sp_le
      _ = ((d * M + 1) ^ (primesUpTo Y \ d.primeFactors).card * roughCofactor Y P_M) *
            M.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h_comb (Nat.factorial_pos M)

/-- Exact Pre-Sieved Progression Bridge to `smoothShiftedPrimes y (2 * d * M)`:
if `2 ≤ y`, `1 ≤ d`, `1 ≤ M ≤ y`, `z₀ + 1 ≤ 2 * d`, `d` is `y`-smooth, and every prime `p ≤ z₀`
divides `2 * d`, then setting `Y = (2 * d * M + 1) / (z₀ + 1)` forces 100% of prime factors of
`roughCofactor Y (∏ m ∈ Finset.Icc 1 M, (2 * d * m + 1))` into `smoothShiftedPrimes y (2 * d * M)`,
proving
`(2 * d) ^ M ≤ (2 * d * M + 1) ^ ((primesUpTo ((2 * d * M + 1) / (z₀ + 1)) \ (2 * d).primeFactors).card + (smoothShiftedPrimes y (2 * d * M)).card)`! -/
theorem pow_two_mul_le_pow_add_card_smoothShiftedPrimes
    {y z₀ d M : ℕ} (hy : 2 ≤ y) (hd_pos : 1 ≤ d) (hM_pos : 1 ≤ M) (hM_le : M ≤ y)
    (hz₀_le : z₀ + 1 ≤ 2 * d)
    (hd_smooth : d.primeFactors ⊆ primesUpTo y)
    (hd_z₀ : ∀ p ∈ primesUpTo z₀, p ∣ 2 * d) :
    (2 * d) ^ M ≤
      (2 * d * M + 1) ^
        ((primesUpTo ((2 * d * M + 1) / (z₀ + 1)) \ (2 * d).primeFactors).card +
          (smoothShiftedPrimes y (2 * d * M)).card) := by
  let Y := (2 * d * M + 1) / (z₀ + 1)
  let P_M := ∏ m ∈ Finset.Icc 1 M, (2 * d * m + 1)
  let R := P_M.primeFactors \ primesUpTo Y
  have hM_le_Y : M ≤ Y := by
    dsimp [Y]
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : M * (z₀ + 1) ≤ M * (2 * d) := Nat.mul_le_mul_left M hz₀_le
    linarith
  have hR_sub : R ⊆ smoothShiftedPrimes y (2 * d * M) := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hq_pf, hq_not_Y⟩
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hq_dvd_PM : q ∣ P_M := Nat.dvd_of_mem_primeFactors hq_pf
    obtain ⟨m, hm, hq_dvd_m⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd_PM
    rcases Finset.mem_Icc.mp hm with ⟨hm_ge, hm_le⟩
    have hY_lt_q : Y < q := by
      by_contra h_le
      apply hq_not_Y
      unfold primesUpTo
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq_prime.pos, Nat.le_of_not_lt h_le⟩, hq_prime⟩
    have h_gt_M : 2 * d * M + 1 < q * (z₀ + 1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp hY_lt_q
    have h_le_M : 2 * d * m + 1 ≤ 2 * d * M + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (2 * d) hm_le) 1
    have h_gt_m : 2 * d * m + 1 < q * (z₀ + 1) := lt_of_le_of_lt h_le_M h_gt_M
    have h_mem_m :=
      (eq_and_mem_smoothShiftedPrimes_of_prime_dvd_two_mul_add_one
        hy hd_pos hm_ge (hm_le.trans hM_le) hd_smooth hd_z₀ hq_prime hq_dvd_m h_gt_m).2
    unfold smoothShiftedPrimes at h_mem_m ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at h_mem_m ⊢
    exact ⟨⟨h_mem_m.1.1, h_mem_m.1.2.trans h_le_M⟩, h_mem_m.2⟩
  have hR_card : R.card ≤ (smoothShiftedPrimes y (2 * d * M)).card :=
    Finset.card_le_card hR_sub
  have h_rc_le : roughCofactor Y P_M ≤ (2 * d * M + 1) ^ (smoothShiftedPrimes y (2 * d * M)).card := by
    calc
      roughCofactor Y P_M
        = ∏ q ∈ R, q ^ (P_M.factorization q) := rfl
      _ ≤ ∏ _q ∈ R, (2 * d * M + 1) := by
        refine Finset.prod_le_prod' fun q hq => ?_
        rcases Finset.mem_sdiff.mp hq with ⟨hq_pf, hq_not_Y⟩
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
        have hq_dvd_PM : q ∣ P_M := Nat.dvd_of_mem_primeFactors hq_pf
        have hY_lt_q : Y < q := by
          by_contra h_le
          apply hq_not_Y
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hq_prime.pos, Nat.le_of_not_lt h_le⟩, hq_prime⟩
        have hM_lt_q : M < q := lt_of_le_of_lt hM_le_Y hY_lt_q
        obtain ⟨_, _, _, _, h_pow_le⟩ :=
          exists_mem_Icc_factorization_prod_mul_add_one_eq hq_prime hM_lt_q hq_dvd_PM
        exact h_pow_le
      _ = (2 * d * M + 1) ^ R.card := Finset.prod_const (2 * d * M + 1)
      _ ≤ (2 * d * M + 1) ^ (smoothShiftedPrimes y (2 * d * M)).card :=
          Nat.pow_le_pow_right (by omega) hR_card
  rw [pow_add]
  refine (pow_le_pow_mul_roughCofactor_y_prod_mul_add_one (d := 2 * d) (Y := Y) hM_pos).trans ?_
  exact Nat.mul_le_mul_left _ h_rc_le

/-- Pairwise Disjointness of `M`-Rough Prime Factors in Arithmetic Progressions:
for any `d, M : ℕ` and any distinct `m₁, m₂ ∈ Finset.Icc 1 M`, the sets of prime factors `> M`
of `d * m₁ + 1` and `d * m₂ + 1` are disjoint! -/
theorem disjoint_sdiff_primeFactors_mul_add_one_of_ne
    {d M m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 M) (hm₂ : m₂ ∈ Finset.Icc 1 M) (hne : m₁ ≠ m₂) :
    Disjoint ((d * m₁ + 1).primeFactors \ primesUpTo M)
      ((d * m₂ + 1).primeFactors \ primesUpTo M) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_sdiff.mp hp₁ with ⟨hp₁_pf, hp_not_M⟩
  rcases Finset.mem_sdiff.mp hp₂ with ⟨hp₂_pf, _⟩
  rcases Finset.mem_Icc.mp hm₁ with ⟨hm₁_ge, hm₁_le⟩
  rcases Finset.mem_Icc.mp hm₂ with ⟨hm₂_ge, hm₂_le⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp₁_pf
  have hp_dvd₁ : p ^ 1 ∣ d * m₁ + 1 := by
    rw [pow_one]
    exact Nat.dvd_of_mem_primeFactors hp₁_pf
  have hp_dvd₂ : p ^ 1 ∣ d * m₂ + 1 := by
    rw [pow_one]
    exact Nat.dvd_of_mem_primeFactors hp₂_pf
  have hM_lt_p : M < p := by
    by_contra h_le
    apply hp_not_M
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h_dvd_sub : p ^ 1 ∣ m₂ - m₁ :=
      pow_dvd_sub_of_dvd_mul_add_one hp_prime hlt.le hp_dvd₁ hp_dvd₂
    rw [pow_one] at h_dvd_sub
    have hp_le_sub : p ≤ m₂ - m₁ := Nat.le_of_dvd (by omega) h_dvd_sub
    omega
  · have h_dvd_sub : p ^ 1 ∣ m₁ - m₂ :=
      pow_dvd_sub_of_dvd_mul_add_one hp_prime hgt.le hp_dvd₂ hp_dvd₁
    rw [pow_one] at h_dvd_sub
    have hp_le_sub : p ≤ m₁ - m₂ := Nat.le_of_dvd (by omega) h_dvd_sub
    omega

/-- Pairwise Coprimality of `M`-Rough Cofactors in Arithmetic Progressions:
for any `d, M : ℕ` and any distinct `m₁, m₂ ∈ Finset.Icc 1 M`,
`roughCofactor M (d * m₁ + 1)` and `roughCofactor M (d * m₂ + 1)` are coprime! -/
theorem coprime_roughCofactor_mul_add_one_of_ne
    {d M m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 M) (hm₂ : m₂ ∈ Finset.Icc 1 M) (hne : m₁ ≠ m₂) :
    Nat.Coprime (roughCofactor M (d * m₁ + 1)) (roughCofactor M (d * m₂ + 1)) := by
  rw [← Nat.disjoint_primeFactors (roughCofactor_pos M _).ne' (roughCofactor_pos M _).ne']
  exact Disjoint.mono
    (primeFactors_roughCofactor_subset M (d * m₁ + 1))
    (primeFactors_roughCofactor_subset M (d * m₂ + 1))
    (disjoint_sdiff_primeFactors_mul_add_one_of_ne hm₁ hm₂ hne)

/-- Pointwise Bilinear Smooth-Harmonic-Cancellation Remainder-Truncated Selberg Bound at node `u`:
eliminates BOTH `b + 1` AND `M₁ = 3 ^ (36 * (l₁ + 1))` completely, replacing them with
`(a₁ + 2) * U_sum ^ 2` in the denominator! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_half_trunc_bilinear
    {m a₁ a₂ b B R_u U_sum L M z u : ℕ}
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ (R_u : ℝ))
    (h_quad : 8192 * B * R_u ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * B * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    let x := 2 ^ (2 * m + 1)
    let w := 2 ^ (2 * m + 1 - b)
    let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
    (B : ℝ) * (u : ℝ) *
      (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
      (x : ℝ) / 2 := by
  intro x w K
  let U' := (Finset.Icc 1 L).filter
    (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
      u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hKL_le_M : min (x / (u * w)) (x / (u * 2 ^ a₂)) * L ≤ M := by
    have h_div_le : x / (u * w) ≤ 2 ^ b := by
      calc
        x / (u * w) ≤ x / w := Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu_pos) hw_pos
        _ = 2 ^ (2 * m + 1) / 2 ^ (2 * m + 1 - b) := rfl
        _ = 2 ^ (2 * m + 1 - (2 * m + 1 - b)) := Nat.pow_div (Nat.sub_le _ _) (by decide)
        _ = 2 ^ b := by congr 1; omega
    exact (Nat.mul_le_mul_right L ((min_le_left _ _).trans h_div_le)).trans hbLM
  have h_sel :=
    sum_roughMultiplierSieveSet_w_mul_le_bilinear_harmonic_cancel_selberg
      (x := x) (w := w) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂) (j := a₁)
      hu_pos hw_pos hL hy₁₂ hu_rough le_rfl ha₁LM hMz hKL_le_M
  dsimp at h_sel
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hu_real_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h_denom_pos : 0 < ((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 := by positivity
  have h_quad_real :
      8192 * (B : ℝ) * (R_u : ℝ) ≤ ((a₁ : ℝ) + 2) * (U_sum : ℝ) ^ 2 := by
    exact_mod_cast h_quad
  have hU_sq : (U_sum : ℝ) ^ 2 ≤ (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hU_sum 2
  have h_quad_u :
      8192 * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤
        ((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 := by
    calc
      8192 * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2
        ≤ 8192 * (B : ℝ) * (R_u : ℝ) :=
          mul_le_mul_of_nonneg_left hR_u (by positivity)
      _ ≤ ((a₁ : ℝ) + 2) * (U_sum : ℝ) ^ 2 := h_quad_real
      _ ≤ ((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hU_sq (by positivity)
  have h_u_main :
      (B : ℝ) * (u : ℝ) *
        (2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
          (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) ≤ (x : ℝ) / 4 := by
    have h_rewrite :
        (B : ℝ) * (u : ℝ) *
          (2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) =
        (2048 * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 * (x : ℝ)) /
          (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) := by
      ring
    rw [h_rewrite, div_le_div_iff₀ h_denom_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_quad_u hx_pos.le
    linarith
  have h_u_err :
      (B : ℝ) * (u : ℝ) *
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) ≤ (x : ℝ) / 4 := by
    have hw_real_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    have h_cancel :
        (B : ℝ) * (u : ℝ) *
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) =
        (2 * (B : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by
      field_simp [hu_real_pos.ne', hw_real_pos.ne']
    rw [h_cancel, div_le_div_iff₀ hw_real_pos (by positivity)]
    have h_tail_real : 8 * (B : ℝ) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by
      exact_mod_cast h_tail
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left h_sel (by positivity : (0 : ℝ) ≤ (B : ℝ) * (u : ℝ))
  linarith [h1, h_u_main, h_u_err]

/-- `4 ^ t`-free, `(b + 1)`-free, and `M₁`-free Additive-Error Bilinear Smooth-Harmonic-Cancellation
Buchstab Tree Induction: tracks the additive remainder error `(x : ℝ) / 2` across all nodes `u`
of the Buchstab tree using `sum_roughMultiplierSieveSet_w_mul_le_half_trunc_bilinear`, eliminating
`4 ^ t` in front of `G`, `(b + 1)` in `h_quad`, AND `M₁ = 3 ^ (36 * (l₁ + 1))` in `h_quad`! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_trunc_bilinear
    (t : ℕ) {m a₁ a₂ b y₀ d B R_u U_sum L M z u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d)
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ 18 * (d : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ (R_u : ℝ))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad :
      8192 * ((18 * d + 1) ^ t * B) * (4 ^ t * R_u) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * B) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing y₀ B R_u u with
  | zero =>
    simp only [zero_mul, pow_zero, mul_one] at h_reach ⊢
    rw [roughCofactorMultiplierSieveSum_eq_of_le hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_cross : 2 ^ b ≤ u
    · rw [← roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_cross hxz hu_smooth]
      exact Nat.le_add_right _ _
    · let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let RHS := fun u' y' => ∑ k ∈ K, (roughMultiplierSieveSet x 0 y' (k * u')).card
      let G := fun u' y' => roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y'
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have hB' : 1 ≤ (18 * d + 1) * B := Nat.mul_pos (by omega) hB
      have h_pow_pos : 1 ≤ (18 * d + 1) ^ t := Nat.one_le_pow _ _ (by omega)
      have h4_pos : 1 ≤ 4 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      have hB'_le : (18 * d + 1) * B ≤ (18 * d + 1) ^ (t + 1) * B := by
        rw [_root_.pow_succ']
        exact Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ h_pow_pos)
      have hR_le : R_u ≤ 4 ^ (t + 1) * R_u := Nat.le_mul_of_pos_left R_u h4_pos
      have h_quad₀ : 8192 * ((18 * d + 1) * B) * R_u ≤ (a₁ + 2) * U_sum ^ 2 := by
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8192 hB'_le) hR_le).trans h_quad
      have h_tail₀ : 8 * ((18 * d + 1) * B) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
        exact (Nat.mul_le_mul_right (z ^ 4) (Nat.mul_le_mul_left 8 hB'_le)).trans h_tail
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_trunc_bilinear
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          ha₁₂ hb_le hL ha₁LM hbLM hMz hU_sum hB' hu_pos hu_rough hR_u h_quad₀ h_tail₀
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                ((x : ℝ) / ((18 * (d : ℝ) + 1))) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero,
            hp_prime.primeFactors, Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors]
          exact Finset.union_subset hu_smooth (Finset.singleton_subset_iff.mpr hp_up₂)
        have hR_up : (((u * p : ℕ) : ℝ) / (((u * p).totient : ℕ) : ℝ)) ^ 2 ≤ ((4 * R_u : ℕ) : ℝ) :=
          div_totient_mul_prime_sq_le hu_pos hp_prime hR_u
        have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
        have hp1_le : p - 1 ≤ 2 ^ a₂ := by
          have hp_le₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
          omega
        have h_reach' : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
          calc
            2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
            _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by
                rw [add_comm t 1, add_mul, one_mul, pow_add, mul_assoc]
            _ ≤ (u * p) * 2 ^ (t * a₁) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
        have h_pow_B : (18 * d + 1) ^ t * ((18 * d + 1) * B) = (18 * d + 1) ^ (t + 1) * B := by
          rw [_root_.pow_succ']
          ring
        have h_pow_R : 4 ^ t * (4 * R_u) = 4 ^ (t + 1) * R_u := by
          rw [_root_.pow_succ']
          ring
        have h_quad' :
            8192 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) * (4 ^ t * (4 * R_u)) ≤
              (a₁ + 2) * U_sum ^ 2 := by
          rw [h_pow_B, h_pow_R]
          exact h_quad
        have h_tail' :
            8 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
          rw [h_pow_B]
          exact h_tail
        have h_ih_nat := ih hp1_ge hp1_le hB' hup_pos hup_odd hup_rough hup_smooth hR_up
          h_reach' h_quad' h_tail'
        have h_ih_real :
            2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) +
                (x : ℝ) := by
          exact_mod_cast h_ih_nat
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
        have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
        have h_div_pos : (0 : ℝ) < (18 * (d : ℝ) + 1) * (p : ℝ) := mul_pos hd1_pos hp_pos
        have h_diff :
            2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
              (x : ℝ) := by
          linarith
        have h_div_le := div_le_div_of_nonneg_right h_diff h_div_pos.le
        have h_factor :
            (2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
              ((18 * (d : ℝ) + 1) * (p : ℝ)) =
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
          field_simp [hd1_pos.ne', hp_pos.ne']
        have h_rhs_eq :
            (x : ℝ) / ((18 * (d : ℝ) + 1) * (p : ℝ)) =
              ((x : ℝ) / (18 * (d : ℝ) + 1)) * ((1 : ℝ) / (p : ℝ)) := by
          rw [mul_one_div, div_div]
        linarith [h_div_le, h_factor, h_rhs_eq]
      have h_sub_sdiff : P_sdiff ⊆ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁) :=
        Finset.sdiff_subset_sdiff le_rfl (primesUpTo_mono hy₀_ge)
      have h_inv_sdiff : (∑ p ∈ P_sdiff, (1 : ℝ) / (p : ℝ)) ≤ 18 * (d : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            ((x : ℝ) / (18 * (d : ℝ) + 1)) * (∑ p ∈ P_sdiff, (1 : ℝ) / (p : ℝ)) ≤
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
          calc
            ((x : ℝ) / (18 * (d : ℝ) + 1)) * (∑ p ∈ P_sdiff, (1 : ℝ) / (p : ℝ))
              ≤ ((x : ℝ) / (18 * (d : ℝ) + 1)) * (18 * (d : ℝ)) :=
                mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity)
            _ = ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by ring
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hd1_pos]
        have h_cast : (((18 * d + 1) * B : ℕ) : ℝ) = (18 * (d : ℝ) + 1) * (B : ℝ) := by
          push_cast
          ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_sum_frac :
          (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) +
            ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) = (x : ℝ) := by
        have hd1_ne : (18 * (d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hd1_ne]
        ring
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div, h_sum_frac]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `4 ^ t`-free, `(b + 1)`-free, and `M₁`-free Remainder-Truncated Bilinear Buchstab Tree
theorem for `roughCofactorShiftedPrimes`: combines
`sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_trunc_bilinear` with
Chebyshev's root bound! -/
theorem roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
    (t : ℕ) {m a₁ a₂ b d U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_mul_of_le_two_pow_mul ha₂_d
  have hR_one : (((1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ)) ^ 2 ≤ ((1 : ℕ) : ℝ) := by norm_num
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (t * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) h_reach
  have h_quad_one :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * (4 ^ t * 1) ≤ (a₁ + 2) * U_sum ^ 2 := by
    simpa only [mul_one] using h_quad
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_trunc_bilinear
      t ha₁ le_rfl hy₁₂ ha₁₂ hb_le hL ha₁LM hbLM hMz hU_sum hd_pos h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) hR_one h_reach_pow h_quad_one h_tail
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `4 ^ t`-free, `(b + 1)`-free, and `M₁`-free Remainder-Truncated Bilinear Buchstab Tree
theorem for `smoothShiftedPrimes`: setting `b = 2 * m + 1 - a₂` in
`roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear` yields
`2 ^ (2 * m + 1) ≤ 12 * (m + 1) * (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card`! -/
theorem smoothShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
    (t : ℕ) {m a₁ a₂ d U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
      t hm ha₁ ha₁₂ hb_le hL ha₁LM hbLM hMz hU_sum hd_pos ha₂_d h_reach h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear`
combined with `exists_totient_fiber_gt_of_roughCofactorShiftedPrimes_linear_k`. -/
theorem exists_totient_fiber_gt_of_additive_tree_trunc_bilinear
    (t : ℕ) {m a₁ a₂ b d U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
      t hm ha₁ ha₁₂ hb_le hL ha₁LM hbLM hMz hU_sum hd_pos ha₂_d h_reach h_quad h_tail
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

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear`. -/
theorem exists_totient_fiber_gt_of_smooth_additive_tree_trunc_bilinear
    (t : ℕ) {m a₁ a₂ d U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
      t hm ha₁ ha₁₂ hL ha₁LM hbLM hMz hU_sum hd_pos ha₂_d h_reach h_quad h_tail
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

/-- Reverse Bilinear Smooth-Rough Factorization Inequality:
every `y₂`-smooth integer `m ∈ [1, N]` factors uniquely as `smoothPart y₁ m * roughCofactor y₁ m`
with `smoothPart y₁ m ∈ S₁` (`[1, N]`, `y₁`-smooth) and `roughCofactor y₁ m ∈ U'` (`[1, L]`,
`(y₁, y₂]`-smooth) whenever `N ≤ L`. Consequently,
`∑ m ∈ S₂, 1 / m ≤ (∑ k ∈ S₁, 1 / k) * (∑ u' ∈ U', 1 / u')`. -/
theorem sum_smooth_inv_le_mul_sum_smooth_rough_inv (y₁ y₂ : ℕ) {N L : ℕ} (hNL : N ≤ L) :
    let S₂ := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
    let S₁ := (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ primesUpTo y₁)
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ≤
      (∑ k ∈ S₁, (1 : ℝ) / (k : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
  intro S₂ S₁ U'
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let g : ℕ → ℕ × ℕ := fun m => (smoothPart y₁ m, roughCofactor y₁ m)
  have hg_inj : Set.InjOn g ↑S₂ := by
    intro m₁ hm₁ m₂ hm₂ h_eq
    have hm₁_ne : m₁ ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      omega
    have hm₂_ne : m₂ ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
      omega
    have h1 : smoothPart y₁ m₁ = smoothPart y₁ m₂ := congrArg Prod.fst h_eq
    have h2 : roughCofactor y₁ m₁ = roughCofactor y₁ m₂ := congrArg Prod.snd h_eq
    calc
      m₁ = smoothPart y₁ m₁ * roughCofactor y₁ m₁ := (smoothPart_mul_roughCofactor y₁ hm₁_ne).symm
      _ = smoothPart y₁ m₂ * roughCofactor y₁ m₂ := by rw [h1, h2]
      _ = m₂ := smoothPart_mul_roughCofactor y₁ hm₂_ne
  have hg_sub : S₂.image g ⊆ S₁ ×ˢ U' := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rcases Finset.mem_filter.mp hm with ⟨hm_Icc, hm_smooth⟩
    rcases Finset.mem_Icc.mp hm_Icc with ⟨hm_ge1, hm_leN⟩
    have hm_ne : m ≠ 0 := by omega
    have h_mul := smoothPart_mul_roughCofactor y₁ hm_ne
    have hk_pos : 1 ≤ smoothPart y₁ m := smoothPart_pos y₁ m
    have hu_pos : 1 ≤ roughCofactor y₁ m := roughCofactor_pos y₁ m
    have hk_le : smoothPart y₁ m ≤ N := by
      have : smoothPart y₁ m ≤ smoothPart y₁ m * roughCofactor y₁ m :=
        Nat.le_mul_of_pos_right _ hu_pos
      omega
    have hu_le : roughCofactor y₁ m ≤ L := by
      have : roughCofactor y₁ m ≤ smoothPart y₁ m * roughCofactor y₁ m :=
        Nat.le_mul_of_pos_left _ hk_pos
      omega
    have hk_mem : smoothPart y₁ m ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, primeFactors_smoothPart_subset y₁ m⟩
    have hu_sub_sdiff := primeFactors_roughCofactor_subset y₁ m
    have hu_disj : Disjoint (roughCofactor y₁ m).primeFactors (primesUpTo y₁) := by
      rw [Finset.disjoint_left]
      intro q hq
      exact (Finset.mem_sdiff.mp (hu_sub_sdiff hq)).2
    have hu_smooth : (roughCofactor y₁ m).primeFactors ⊆ primesUpTo y₂ := by
      intro q hq
      exact hm_smooth (Finset.mem_sdiff.mp (hu_sub_sdiff hq)).1
    have hu_mem : roughCofactor y₁ m ∈ U' :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_disj, hu_smooth⟩
    exact Finset.mem_product.mpr ⟨hk_mem, hu_mem⟩
  have h_sum_eq :
      (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) =
        ∑ p ∈ S₂.image g, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) := by
    rw [Finset.sum_image hg_inj]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hm_ne : m ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      omega
    have h_mul : (smoothPart y₁ m : ℝ) * (roughCofactor y₁ m : ℝ) = (m : ℝ) := by
      exact_mod_cast smoothPart_mul_roughCofactor y₁ hm_ne
    dsimp [g]
    rw [one_div_mul_one_div, h_mul]
  rw [h_sum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hg_sub (fun _ _ _ => by positivity)

/-- Helper for `le_sum_smooth_rough_inv_of_two_pow_le`: avoids `norm_num`/`positivity` unfolding
large powers like `3 ^ (36 * (l₁ + 1))`. -/
lemma le_sum_smooth_rough_inv_of_sum_le
    {a₁ a₂ L M₁ : ℕ} (hM₁ : 0 < M₁) (ha₂L : 2 ^ a₂ ≤ L)
    (hS₁_le :
      (∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ a₂)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (1 : ℝ) / (k : ℝ)) ≤ (M₁ : ℝ)) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
        u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
    ((a₂ + 2 : ℝ) / (2 * (M₁ : ℝ))) ≤
      ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
  intro U'
  let S₂ := (Finset.Icc 1 (2 ^ a₂)).filter (fun m => m.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₁ := (Finset.Icc 1 (2 ^ a₂)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  have hS₂_eq : S₂ = Finset.Icc 1 (2 ^ a₂) := by
    ext m
    simp only [S₂, Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hm p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hp_le.trans hm.2⟩, hp_prime⟩
  have h_harm : (a₂ + 2 : ℝ) / 2 ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    rw [hS₂_eq]
    have h := le_sum_Icc_two_pow_inv a₂
    linarith
  have h_rev := sum_smooth_inv_le_mul_sum_smooth_rough_inv (2 ^ a₁) (2 ^ a₂) ha₂L
  have hU_nonneg : (0 : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have h_mul_le :
      (a₂ + 2 : ℝ) / 2 ≤
        (M₁ : ℝ) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
    calc
      (a₂ + 2 : ℝ) / 2 ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := h_harm
      _ ≤ (∑ k ∈ S₁, (1 : ℝ) / (k : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := h_rev
      _ ≤ (M₁ : ℝ) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
        mul_le_mul_of_nonneg_right hS₁_le hU_nonneg
  rw [div_le_iff₀ (mul_pos zero_lt_two hM₁_pos)]
  linarith

/-- Explicit lower bound on the `(2 ^ a₁, 2 ^ a₂]`-smooth harmonic sum `∑ u' ∈ U', 1 / u'`
whenever `a₁ + 1 ≤ 2 ^ l₁` and `2 ^ a₂ ≤ L`: combines `le_sum_Icc_two_pow_inv`,
`sum_smooth_inv_le_mul_sum_smooth_rough_inv`, and `div_totient_prod_primesUpTo_two_pow_le`. -/
theorem le_sum_smooth_rough_inv_of_two_pow_le
    {a₁ a₂ l₁ L : ℕ} (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (ha₂L : 2 ^ a₂ ≤ L) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
        u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
    ((a₂ + 2 : ℝ) / (2 * ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ))) ≤
      ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
  have hS₁_le :
      (∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ a₂)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (1 : ℝ) / (k : ℝ)) ≤ ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ) := by
    let P₁ := ∏ p ∈ primesUpTo (2 ^ a₁), p
    have hP₁_pos : 0 < P₁ :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    have hP₁_pf : P₁.primeFactors = primesUpTo (2 ^ a₁) :=
      Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2
    have h_euler :=
      sum_Icc_filter_primeFactors_subset_inv_le_div_totient
        (2 ^ a₂) (primesUpTo (2 ^ a₁)) hP₁_pos (le_of_eq hP₁_pf.symm)
    exact h_euler.trans (div_totient_prod_primesUpTo_two_pow_le ha₁_l)
  exact le_sum_smooth_rough_inv_of_sum_le (Nat.pow_pos (by decide)) ha₂L hS₁_le

/-- Helper for casting `2 * M₁ * U_sum ≤ a₂ + 2` to `(U_sum : ℝ) ≤ (a₂ + 2) / (2 * M₁)`. -/
lemma cast_le_div_two_mul_of_mul_le {M₁ U_sum a₂ : ℕ} (hM₁ : 0 < M₁)
    (h : 2 * M₁ * U_sum ≤ a₂ + 2) :
    (U_sum : ℝ) ≤ (a₂ + 2 : ℝ) / (2 * (M₁ : ℝ)) := by
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have h_cast : (2 : ℝ) * (M₁ : ℝ) * (U_sum : ℝ) ≤ (a₂ + 2 : ℝ) := by
    exact_mod_cast h
  rw [le_div_iff₀ (mul_pos zero_lt_two hM₁_pos)]
  linarith

/-- Pure-`ℕ` `4 ^ t`-free and `(b + 1)`-free Bilinear Buchstab Tree theorem for
`roughCofactorShiftedPrimes` with `U_sum` discharged via `le_sum_smooth_rough_inv_of_two_pow_le`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear_nat
    (t : ℕ) {m a₁ a₂ l₁ b d U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hb_le : b ≤ 2 * m + 1)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
    t hm ha₁ ha₁₂ hb_le hL ha₁LM hbLM hMz hU_real hd_pos ha₂_d h_reach h_quad h_tail

/-- Pure-`ℕ` `4 ^ t`-free and `(b + 1)`-free Bilinear Buchstab Tree theorem for
`smoothShiftedPrimes` with `U_sum` discharged via `le_sum_smooth_rough_inv_of_two_pow_le`! -/
theorem smoothShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear_nat
    (t : ℕ) {m a₁ a₂ l₁ d U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact smoothShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear
    t hm ha₁ ha₁₂ hL ha₁LM hbLM hMz hU_real hd_pos ha₂_d h_reach h_quad h_tail

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_additive_tree_trunc_bilinear_nat
    (t : ℕ) {m a₁ a₂ l₁ b d U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hb_le : b ≤ 2 * m + 1)
    (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact exists_totient_fiber_gt_of_additive_tree_trunc_bilinear
    t hm ha₁ ha₂_ge5 ha₁₂ hb_le ha₂_w hL ha₁LM hbLM hMz hU_real hd_pos ha₂_d
    h_reach h_quad h_tail h_pigeonhole

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_additive_tree_trunc_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_smooth_additive_tree_trunc_bilinear_nat
    (t : ℕ) {m a₁ a₂ l₁ d U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (hd_pos : 1 ≤ d) (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      8192 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 4 ^ t ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact exists_totient_fiber_gt_of_smooth_additive_tree_trunc_bilinear
    t hm ha₁ ha₂_ge5 ha₁₂ hL ha₁LM hbLM hMz hU_real hd_pos ha₂_d
    h_reach h_quad h_tail h_pigeonhole

/-- Sub-critical prime window reciprocal bound: for any `a₁, b : ℕ` with `36 * (b - a₁) ≤ a₁ + 2`
(without even requiring `a₁ ≤ b`!), the sum of `1 / p` over `p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁)`
is at most `1 / 2`! -/
theorem sum_sdiff_primesUpTo_two_pow_inv_le_half_of_subcritical
    {a₁ b : ℕ} (h_win : 36 * (b - a₁) ≤ a₁ + 2) :
    (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / 2 := by
  by_cases hab : a₁ ≤ b
  · refine (sum_sdiff_primesUpTo_two_pow_inv_le_div hab).trans ?_
    have ha₁2_pos : (0 : ℝ) < (a₁ : ℝ) + 2 := by positivity
    rw [div_le_iff₀ ha₁2_pos]
    have h_cast : 36 * ((b - a₁ : ℕ) : ℝ) ≤ (a₁ : ℝ) + 2 := by exact_mod_cast h_win
    linarith
  · have hba : 2 ^ b ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_ge hab)
    have h_empty : primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (primesUpTo_mono hba)
    rw [h_empty, Finset.sum_empty]
    norm_num

/-- Depth-independent (`t`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free) Additive-Error Buchstab Tree
Induction on a sub-critical active-child prime window (`∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), 1 / p ≤ 1 / 2`):
because any child `p > 2 ^ b` satisfies `2 ^ b ≤ u * p` and hence `RHS (u * p) (p - 1) = G (u * p) (p - 1)`
with ZERO additive error, only active children `p ≤ 2 ^ b` contribute error, decoupling `a₂` completely! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_trunc
    (t : ℕ) {m a₁ a₂ b y₀ B u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / 2)
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad : 1327104 * (2 * B) * 9 * (b + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * (2 * B) ≤ 2 ^ (a₂ / 9)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing y₀ u with
  | zero =>
    simp only [zero_mul, pow_zero, mul_one] at h_reach ⊢
    rw [roughCofactorMultiplierSieveSum_eq_of_le hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_cross : 2 ^ b ≤ u
    · rw [← roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_cross hxz hu_smooth]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_cross
      have hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ ((9 : ℕ) : ℝ) := by
        simpa using div_totient_sq_le_nine_of_disjoint_primesUpTo hu_pos hu_le_b hb_pow hu_rough
      let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let RHS := fun u' y' => ∑ k ∈ K, (roughMultiplierSieveSet x 0 y' (k * u')).card
      let G := fun u' y' => roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y'
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have h2B : 1 ≤ 2 * B := by omega
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_trunc
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          hb_le h2B hu_pos hu_rough hR_u h_quad h_tail
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                (x : ℝ) * (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        by_cases hpb : p ≤ 2 ^ b
        · rw [if_pos hpb]
          have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
          have hp1_le : p - 1 ≤ 2 ^ a₂ := by
            have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
            omega
          have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
            calc
              2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
              _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                  rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
              _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
              _ ≤ (u * p) * 2 ^ (t * a₁) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
          have h_ih :=
            ih hp1_ge hp1_le hup_pos hup_odd hup_rough hup_smooth h_reach_up
          have h_ih_real :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) + (x : ℝ) := by
            exact_mod_cast h_ih
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have h_diff :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
                (x : ℝ) := by
            linarith
          have h_div_le := div_le_div_of_nonneg_right h_diff hp_pos.le
          have h_factor :
              (2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
                (p : ℝ) =
              2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
            field_simp [hp_pos.ne']
          have h_rhs_eq : (x : ℝ) / (p : ℝ) = (x : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div]
          linarith [h_div_le, h_factor, h_rhs_eq]
        · rw [if_neg hpb, mul_zero, add_zero]
          have hup_ge_b : 2 ^ b ≤ u * p :=
            (Nat.le_of_not_ge hpb).trans (Nat.le_mul_of_pos_left p hu_pos)
          have h_eq : RHS (u * p) (p - 1) = G (u * p) (p - 1) :=
            (roughCofactorMultiplierSieveSum_eq_of_le
              hy₁ hy₁₂ Nat.one_le_two_pow hup_ge_b hxz hup_smooth).symm
          rw [h_eq]
      have h_sub_sdiff :
          P_sdiff.filter (fun p => p ≤ 2 ^ b) ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_sdiff, hpb⟩
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun h_a₁ => hp_not_y₀ (primesUpTo_mono hy₀_ge h_a₁)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpb⟩, hp_prime⟩
      have h_inv_sdiff :
          (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (1 : ℝ) / 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              (x : ℝ) / 2 := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            (x : ℝ) * (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (x : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity : (0 : ℝ) ≤ (x : ℝ))
          linarith
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (x : ℝ) / 2 := by
        have h_cast : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free Buchstab Tree theorem for
`roughCofactorShiftedPrimes` on a sub-critical active-child window `36 * (b - a₁) ≤ a₁ + 2`
(completely decoupling `a₂` from the window)! -/
theorem roughCofactorShiftedPrimes_card_ge_of_subcritical_window_trunc
    {m a₁ a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 143327232 * (m + 1) * (b + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 96 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_half_of_subcritical h_win
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (b * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right b ha₁)
  have h_quad' : 1327104 * (2 * (6 * (m + 1))) * 9 * (b + 1) ≤ (a₂ + 2) ^ 2 := by
    linarith
  have h_tail' : 8 * (2 * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9) := by
    linarith
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_trunc
      b ha₁ le_rfl hy₁₂ hb_le hb_pow h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) h_reach_pow h_quad' h_tail'
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free Buchstab Tree theorem for
`smoothShiftedPrimes` on a sub-critical active-child window `36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2`! -/
theorem smoothShiftedPrimes_card_ge_of_subcritical_window_trunc
    {m a₁ a₂ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 143327232 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 96 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_trunc
      hm ha₁ ha₁₂ hb_le hb_pow h_win h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Depth-independent (`t`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free, `(b + 1)`-free, `M₁`-free)
Bilinear Additive-Error Buchstab Tree Induction on a sub-critical active-child prime window
(`∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), 1 / p ≤ 1 / 2`)! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_bilinear
    (t : ℕ) {m a₁ a₂ b y₀ B U_sum L M z u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / 2)
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad : 8192 * (2 * B) * 9 ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 8 * (2 * B) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing y₀ u with
  | zero =>
    simp only [zero_mul, pow_zero, mul_one] at h_reach ⊢
    rw [roughCofactorMultiplierSieveSum_eq_of_le hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_cross : 2 ^ b ≤ u
    · rw [← roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_cross hxz hu_smooth]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_cross
      have hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ ((9 : ℕ) : ℝ) := by
        simpa using div_totient_sq_le_nine_of_disjoint_primesUpTo hu_pos hu_le_b hb_pow hu_rough
      let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let RHS := fun u' y' => ∑ k ∈ K, (roughMultiplierSieveSet x 0 y' (k * u')).card
      let G := fun u' y' => roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y'
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have h2B : 1 ≤ 2 * B := by omega
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_trunc_bilinear
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          ha₁₂ hb_le hL ha₁LM hbLM hMz hU_sum h2B hu_pos hu_rough hR_u h_quad h_tail
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                (x : ℝ) * (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        by_cases hpb : p ≤ 2 ^ b
        · rw [if_pos hpb]
          have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
          have hp1_le : p - 1 ≤ 2 ^ a₂ := by
            have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
            omega
          have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
            calc
              2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
              _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                  rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
              _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
              _ ≤ (u * p) * 2 ^ (t * a₁) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
          have h_ih :=
            ih hp1_ge hp1_le hup_pos hup_odd hup_rough hup_smooth h_reach_up
          have h_ih_real :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) + (x : ℝ) := by
            exact_mod_cast h_ih
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have h_diff :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
                (x : ℝ) := by
            linarith
          have h_div_le := div_le_div_of_nonneg_right h_diff hp_pos.le
          have h_factor :
              (2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
                (p : ℝ) =
              2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
            field_simp [hp_pos.ne']
          have h_rhs_eq : (x : ℝ) / (p : ℝ) = (x : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div]
          linarith [h_div_le, h_factor, h_rhs_eq]
        · rw [if_neg hpb, mul_zero, add_zero]
          have hup_ge_b : 2 ^ b ≤ u * p :=
            (Nat.le_of_not_ge hpb).trans (Nat.le_mul_of_pos_left p hu_pos)
          have h_eq : RHS (u * p) (p - 1) = G (u * p) (p - 1) :=
            (roughCofactorMultiplierSieveSum_eq_of_le
              hy₁ hy₁₂ Nat.one_le_two_pow hup_ge_b hxz hup_smooth).symm
          rw [h_eq]
      have h_sub_sdiff :
          P_sdiff.filter (fun p => p ≤ 2 ^ b) ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_sdiff, hpb⟩
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun h_a₁ => hp_not_y₀ (primesUpTo_mono hy₀_ge h_a₁)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpb⟩, hp_prime⟩
      have h_inv_sdiff :
          (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (1 : ℝ) / 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              (x : ℝ) / 2 := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            (x : ℝ) * (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (x : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity : (0 : ℝ) ≤ (x : ℝ))
          linarith
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (x : ℝ) / 2 := by
        have h_cast : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free, `(b + 1)`-free, `M₁`-free
Bilinear Buchstab Tree theorem for `roughCofactorShiftedPrimes` on a sub-critical active-child window
`36 * (b - a₁) ≤ a₁ + 2` (completely decoupling `a₂` from the window)! -/
theorem roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear
    {m a₁ a₂ b U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_half_of_subcritical h_win
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (b * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right b ha₁)
  have h_quad' : 8192 * (2 * (6 * (m + 1))) * 9 ≤ (a₁ + 2) * U_sum ^ 2 := by
    linarith
  have h_tail' : 8 * (2 * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    linarith
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_bilinear
      b ha₁ le_rfl hy₁₂ ha₁₂ hb_le hb_pow hL ha₁LM hbLM hMz hU_sum h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) h_reach_pow h_quad' h_tail'
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free, `(b + 1)`-free, `M₁`-free
Bilinear Buchstab Tree theorem for `smoothShiftedPrimes` on a sub-critical active-child window
`36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2`! -/
theorem smoothShiftedPrimes_card_ge_of_subcritical_window_bilinear
    {m a₁ a₂ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear
      hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hbLM hMz hU_sum h_win h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Root-level Asymmetric Bilinear Smooth-Harmonic-Cancellation Selberg Bound:
summing `roughMultiplierSieveSet x w y₂ k` directly over all `y₂`-smooth `k` (without splitting
`k` into `k₁ * u` in the numerator!), Copy 1 of `∑ m ∈ S₂(M), 1 / m` in the 2-residue Selberg
denominator cancels the ENTIRE `y₂`-smooth multiplier sum `∑ k ∈ K_min, 1 / k` identically whenever
`min (x / w) (x / y₂) ≤ M`, while Copy 2 factors bilinearly as
`((j + 2) / 2) * ∑ u' ∈ U'(L), 1 / u'` whenever `2 ^ j * L ≤ M`! -/
theorem sum_roughMultiplierSieveSet_w_le_root_bilinear_harmonic_cancel_selberg
    {x w y₁ y₂ j L M z : ℕ} (hw : 1 ≤ w) (hL : 1 ≤ L) (hy₁₂ : y₁ ≤ y₂)
    (hjy₁ : 2 ^ j ≤ y₁) (hjLM : 2 ^ j * L ≤ M) (hMz : M * M ≤ z)
    (hK_le_M : min (x / w) (x / y₂) ≤ M) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ k ∈ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo y₂),
      ((roughMultiplierSieveSet x w y₂ k).card : ℝ)) ≤
      2048 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) +
        2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ) := by
  intro U'
  have hy₁_pos : 1 ≤ y₁ := Nat.one_le_two_pow.trans hjy₁
  have hy₂_pos : 1 ≤ y₂ := hy₁_pos.trans hy₁₂
  have hM_pos : 1 ≤ M := (Nat.mul_pos Nat.one_le_two_pow hL).trans_le hjLM
  let K := min (x / w) (x / y₂)
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo y₂)
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let S₁_j := (Finset.Icc 1 (2 ^ j)).filter (fun m => m.primeFactors ⊆ primesUpTo y₁)
  have h_eq_nat :
      (∑ k ∈ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo y₂),
        (roughMultiplierSieveSet x w y₂ k).card) =
      ∑ k ∈ K_min, (roughMultiplierSieveSet x w y₂ k).card := by
    have h_sub : K_min ⊆ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo y₂) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk_icc, hk_sm⟩
      rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkK⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK.trans (min_le_left _ _)⟩, hk_sm⟩
    refine (Finset.sum_subset h_sub ?_).symm
    intro k hk_big hk_not
    rcases Finset.mem_filter.mp hk_big with ⟨hk_icc, hk_sm⟩
    rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hkxw⟩
    have hk_gt : x / y₂ < k := by
      by_contra h_le
      apply hk_not
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1, le_min hkxw (Nat.le_of_not_lt h_le)⟩, hk_sm⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    unfold roughMultiplierSieveSet at hv
    rcases Finset.mem_filter.mp hv with ⟨hv_icc, hv_disj, _⟩
    rcases Finset.mem_Icc.mp hv_icc with ⟨hvw, hvk⟩
    have hv_gt_y₂ : y₂ < v := by
      have hv_ge2 : 2 ≤ v := by omega
      have h_min_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
      have h_min_mem : v.minFac ∈ v.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨h_min_prime, Nat.minFac_dvd v, by omega⟩
      have h_not_up : v.minFac ∉ primesUpTo y₂ := Finset.disjoint_left.mp hv_disj h_min_mem
      have h_gt : y₂ < v.minFac := by
        by_contra h_le
        apply h_not_up
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨h_min_prime.one_lt.le, Nat.le_of_not_lt h_le⟩, h_min_prime⟩
      exact h_gt.trans_le (Nat.minFac_le (by omega))
    have hkv_gt : x < k * v := by
      have h1 : x < k * y₂ := (Nat.div_lt_iff_lt_mul hy₂_pos).mp hk_gt
      have h2 : k * y₂ < k * v := Nat.mul_lt_mul_of_pos_left hv_gt_y₂ hk1
      exact h1.trans h2
    have hkv_le : v * k ≤ x := (Nat.le_div_iff_mul_le hk1).mp hvk
    nlinarith
  have h_eq_real :
      (∑ k ∈ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo y₂),
        ((roughMultiplierSieveSet x w y₂ k).card : ℝ)) =
      ∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ k).card : ℝ) := by
    exact_mod_cast h_eq_nat
  rw [h_eq_real]
  have h1_mem_S₂ : 1 ∈ S₂ := by
    dsimp [S₂]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM_pos⟩, by simp⟩
  have hS₂_pos : 0 < ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (fun _ _ => by positivity) h1_mem_S₂
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h_dyadic_sub : Finset.Icc 1 (2 ^ j) ⊆ S₁_j := by
    intro m hm
    dsimp [S₁_j]
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
    refine ⟨⟨hm1, hmj⟩, ?_⟩
    intro p hp
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨hp_prime.pos, (hpm.trans hmj).trans hjy₁⟩, hp_prime⟩
  have h_dyadic_le_S₁j : ((j : ℝ) + 2) / 2 ≤ ∑ m₁ ∈ S₁_j, (1 : ℝ) / (m₁ : ℝ) := by
    have h1 : ((j : ℝ) + 2) / 2 = 1 + (j : ℝ) / 2 := by ring
    rw [h1]
    exact (le_sum_Icc_two_pow_inv j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h_dyadic_sub (fun _ _ _ => by positivity))
  have h_copy2 :
      (((j : ℝ) + 2) / 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ≤
        ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    refine le_trans ?_ (mul_sum_smooth_rough_inv_le_sum_smooth_inv hy₁₂ hjLM)
    exact mul_le_mul_of_nonneg_right h_dyadic_le_S₁j hU'_pos.le
  have h_prod_S₂ :
      (((j : ℝ) + 2) / 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
        (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ≤
        (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    calc
      (((j : ℝ) + 2) / 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
          (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
        = (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
            ((((j : ℝ) + 2) / 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by ring
      _ ≤ (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h_copy2 hS₂_pos.le
      _ = (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by ring
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_term :
      (∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ k).card : ℝ)) ≤
        ∑ k ∈ K_min,
          ((8 * (x : ℝ) /
              (((j : ℝ) + 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
                (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) +
            2 * (z : ℝ) ^ 4) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_filter.mp hk with ⟨hk_icc, _⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
    have h_sel := card_roughMultiplierSieveSet_le_smooth_harmonic_selberg
      (x := x) (y := y₂) hk1 hw hM_pos hMz
    refine le_trans h_sel (add_le_add ?_ le_rfl)
    have hk_tot_pos : (0 : ℝ) < (k.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hk1
    have h_denom_le :
        (k.totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
            (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) ≤
          (k.totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_prod_S₂ (by positivity)
    have h_lhs_denom_pos :
        0 < (k.totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
            (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by positivity
    calc
      4 * (k : ℝ) * (x : ℝ) /
          ((k.totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2)
        ≤ 4 * (k : ℝ) * (x : ℝ) /
            ((k.totient : ℝ) ^ 2 *
              ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
                (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) h_lhs_denom_pos h_denom_le
      _ = (8 * (x : ℝ) /
            (((j : ℝ) + 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
              (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) *
          ((k : ℝ) / (k.totient : ℝ) ^ 2) := by
          field_simp [hk_tot_pos.ne', hj_pos.ne', hS₂_pos.ne', hU'_pos.ne']
          ring
  refine le_trans h_term ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have hK_sub_S₂ : K_min ⊆ S₂ := by
      intro k hk
      dsimp [K_min, S₂] at hk ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1, hk.1.2.trans hK_le_M⟩, hk.2⟩
    have h_sum_K_le :
        (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤
          256 * ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
      refine (sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv (primesUpTo y₂) K).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hK_sub_S₂ (fun _ _ _ => by positivity))
        (by positivity)
    calc
      (8 * (x : ℝ) /
          (((j : ℝ) + 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
            (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) *
          (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2)
        ≤ (8 * (x : ℝ) /
            (((j : ℝ) + 2) * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) *
              (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) *
            (256 * ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_K_le (by positivity)
      _ = 2048 * (x : ℝ) / (((j : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by
          field_simp [hj_pos.ne', hS₂_pos.ne', hU'_pos.ne']
          ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h_card_nat : K_min.card ≤ x / w := by
      have h1 : K_min.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact h1.trans (min_le_left _ _)
    have h_card_real : (K_min.card : ℝ) ≤ (x : ℝ) / (w : ℝ) := by
      have h1 : (K_min.card : ℝ) ≤ ((x / w : ℕ) : ℝ) := by exact_mod_cast h_card_nat
      have h2 : ((x / w : ℕ) : ℝ) ≤ (x : ℝ) / (w : ℝ) := Nat.cast_div_le
      exact h1.trans h2
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((x : ℝ) / (w : ℝ)) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ) := by ring

/-- Pure-`ℕ` Tree-Free (`t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free, `(b + 1)`-free,
`M₁`-free) Root Bilinear Harmonic-Cancellation theorem for `roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
    {m a₁ a₂ b U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : min (2 ^ b) (2 ^ (2 * m + 1 - a₂)) ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let U' := (Finset.Icc 1 L).filter
    (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
      u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hy₂ : 2 ≤ 2 ^ a₂ := hy₁.trans hy₁₂
  have hw1 : 1 ≤ w := Nat.one_le_two_pow
  have hwx : w ≤ x := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have h_id :=
    card_primesUpTo_two_mul_sdiff_two_eq_roughCofactorShiftedPrimes_add_sum_roughMultiplierSieveSet
      hy₂ hw1 hwx
  rw [h2x] at h_id
  have h_cheb := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_cheb_id :=
    card_primesUpTo_two_mul_sdiff_two_eq_sum_roughMultiplierSieveSet_zero
      hy₁ (Nat.one_le_two_pow : 1 ≤ x)
  rw [h2x] at h_cheb_id
  have h_base :
      2 * x ≤
        12 * (m + 1) * (primesUpTo (2 ^ (2 * m + 2) + 1) \ {2}).card := by
    dsimp [x] at h_cheb_id ⊢
    rw [h_cheb_id]
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_cheb
      _ = 12 * (m + 1) *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have hK_le_M : min (x / w) (x / 2 ^ a₂) ≤ M := by
    have hxw : x / w = 2 ^ b := by
      dsimp [x, w]
      rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
      congr 1
      omega
    have hxy₂ : x / 2 ^ a₂ ≤ 2 ^ (2 * m + 1 - a₂) := by
      dsimp [x]
      by_cases h_le : a₂ ≤ 2 * m + 1
      · exact le_of_eq (Nat.pow_div h_le (by decide))
      · have h_lt : 2 ^ (2 * m + 1) < 2 ^ a₂ :=
          Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_ge h_le)
        rw [Nat.div_eq_of_lt h_lt]
        exact Nat.zero_le _
    exact (min_le_min (le_of_eq hxw) hxy₂).trans hKM
  have h_sel :=
    sum_roughMultiplierSieveSet_w_le_root_bilinear_harmonic_cancel_selberg
      (x := x) (w := w) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂) (j := a₁)
      hw1 hL hy₁₂ le_rfl ha₁LM hMz hK_le_M
  dsimp at h_sel
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hw_pos : (0 : ℝ) < (w : ℝ) := by dsimp [w]; positivity
  have h_denom_pos : 0 < ((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by positivity
  have h_quad_real :
      49152 * ((m : ℝ) + 1) ≤ ((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
    have h1 : 49152 * ((m : ℝ) + 1) ≤ ((a₁ : ℝ) + 2) * (U_sum : ℝ) := by exact_mod_cast h_quad
    exact h1.trans (mul_le_mul_of_nonneg_left hU_sum (by positivity))
  have h_main :
      12 * ((m : ℝ) + 1) *
        (2048 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) ≤
        (x : ℝ) / 2 := by
    have h_rw :
        12 * ((m : ℝ) + 1) *
          (2048 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)))) =
        (24576 * ((m : ℝ) + 1) * (x : ℝ)) /
          (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by ring
    rw [h_rw, div_le_div_iff₀ h_denom_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      12 * ((m : ℝ) + 1) * (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) ≤ (x : ℝ) / 2 := by
    have h_rw :
        12 * ((m : ℝ) + 1) * (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) =
          (24 * ((m : ℝ) + 1) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by ring
    rw [h_rw, div_le_div_iff₀ hw_pos (by positivity)]
    have h_tail_real : 48 * ((m : ℝ) + 1) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by exact_mod_cast h_tail
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
    linarith
  have h_rem_le :
      12 * (m + 1) *
        (∑ k ∈ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₂)),
          (roughMultiplierSieveSet x w (2 ^ a₂) k).card) ≤ x := by
    have h_mul_sel :=
      mul_le_mul_of_nonneg_left h_sel (by positivity : (0 : ℝ) ≤ 12 * ((m : ℝ) + 1))
    have h_real :
        12 * ((m : ℝ) + 1) *
          (∑ k ∈ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₂)),
            ((roughMultiplierSieveSet x w (2 ^ a₂) k).card : ℝ)) ≤ (x : ℝ) := by
      linarith [h_mul_sel, h_main, h_err]
    exact_mod_cast h_real
  have h_id_mul :
      12 * (m + 1) * (primesUpTo (2 ^ (2 * m + 2) + 1) \ {2}).card =
        12 * (m + 1) * (roughCofactorShiftedPrimes (2 ^ a₂) w (2 ^ (2 * m + 2))).card +
          12 * (m + 1) *
            ∑ k ∈ (Finset.Icc 1 (x / w)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₂)),
              (roughMultiplierSieveSet x w (2 ^ a₂) k).card := by
    rw [h_id, Nat.mul_add]
  dsimp [x, w] at h_base h_rem_le h_id_mul
  omega

/-- Pure-`ℕ` Tree-Free Root Harmonic-Cancellation theorem for `roughCofactorShiftedPrimes`:
setting `a₁ = a₂`, `L = 1`, `U_sum = 1` in
`roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_root_harmonic_cancel
    {m a₂ b M z : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hb_le : b ≤ 2 * m + 1)
    (ha₂M : 2 ^ a₂ ≤ M) (hKM : min (2 ^ b) (2 ^ (2 * m + 1 - a₂)) ≤ M) (hMz : M * M ≤ z)
    (h_quad : 49152 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have ha₂1M : 2 ^ a₂ * 1 ≤ M := by simpa using ha₂M
  have hU_sum :
      let U' := (Finset.Icc (1 : ℕ) 1).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₂)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      ((1 : ℕ) : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    have h1 : (1 : ℕ) ∈ U' := by
      dsimp [U']
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, le_rfl⟩, by simp, by simp⟩
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h_quad' : 49152 * (m + 1) ≤ (a₂ + 2) * 1 := by omega
  exact roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
    hm ha₂ le_rfl hb_le le_rfl ha₂1M hKM hMz hU_sum h_quad' h_tail

/-- Pure-`ℕ` `t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free, `(b + 1)`-free
Bilinear Buchstab Tree theorem for `roughCofactorShiftedPrimes` on a sub-critical active-child
window `36 * (b - a₁) ≤ a₁ + 2` with `U_sum` discharged via `le_sum_smooth_rough_inv_of_two_pow_le`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear_nat
    {m a₁ a₂ l₁ b U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear
    hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hbLM hMz hU_real h_win h_quad h_tail

/-- Pure-`ℕ` `t`-free, `d`-free, `4 ^ t`-free, `(18 * d + 1) ^ t`-free, `(b + 1)`-free
Bilinear Buchstab Tree theorem for `smoothShiftedPrimes` on a sub-critical active-child
window `36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2` with `U_sum` discharged via
`le_sum_smooth_rough_inv_of_two_pow_le`! -/
theorem smoothShiftedPrimes_card_ge_of_subcritical_window_bilinear_nat
    {m a₁ a₂ l₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact smoothShiftedPrimes_card_ge_of_subcritical_window_bilinear
    hm ha₁ ha₁₂ hb_pow hL ha₁LM hbLM hMz hU_real h_win h_quad h_tail

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear`! -/
theorem exists_totient_fiber_gt_of_subcritical_window_bilinear
    {m a₁ a₂ b U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear
      hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hbLM hMz hU_sum h_win h_quad h_tail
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

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_subcritical_window_bilinear`! -/
theorem exists_totient_fiber_gt_of_smooth_subcritical_window_bilinear
    {m a₁ a₂ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_subcritical_window_bilinear
      hm ha₁ ha₁₂ hb_pow hL ha₁LM hbLM hMz hU_sum h_win h_quad h_tail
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

/-- Pure-`ℕ` direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_subcritical_window_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_subcritical_window_bilinear_nat
    {m a₁ a₂ l₁ b U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact exists_totient_fiber_gt_of_subcritical_window_bilinear
    hm ha₁ ha₂_ge5 ha₁₂ hb_le hb_pow ha₂_w hL ha₁LM hbLM hMz hU_real h_win h_quad h_tail h_pigeonhole

/-- Pure-`ℕ` direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_subcritical_window_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_smooth_subcritical_window_bilinear_nat
    {m a₁ a₂ l₁ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 884736 * (m + 1) ≤ (a₁ + 2) * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact exists_totient_fiber_gt_of_smooth_subcritical_window_bilinear
    hm ha₁ ha₂_ge5 ha₁₂ hb_pow hL ha₁LM hbLM hMz hU_real h_win h_quad h_tail h_pigeonhole

/-- Pure-`ℕ` Tree-Free Root Bilinear Harmonic-Cancellation theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
    {m a₁ a₂ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : 2 ^ (2 * m + 1 - a₂) ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have hKM' : min (2 ^ (2 * m + 1 - a₂)) (2 ^ (2 * m + 1 - a₂)) ≤ M := by
    simpa using hKM
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
      hm ha₁ ha₁₂ hb_le hL ha₁LM hKM' hMz hU_sum h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Pure-`ℕ` Tree-Free Root Harmonic-Cancellation theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_root_harmonic_cancel
    {m a₂ M z : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (ha₂M : 2 ^ a₂ ≤ M) (hKM : 2 ^ (2 * m + 1 - a₂) ≤ M) (hMz : M * M ≤ z)
    (h_quad : 49152 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have hKM' : min (2 ^ (2 * m + 1 - a₂)) (2 ^ (2 * m + 1 - a₂)) ≤ M := by
    simpa using hKM
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_root_harmonic_cancel
      hm ha₂ hb_le ha₂M hKM' hMz h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel`! -/
theorem exists_totient_fiber_gt_of_root_bilinear_harmonic_cancel
    {m a₁ a₂ b U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : min (2 ^ b) (2 ^ (2 * m + 1 - a₂)) ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
      hm ha₁ ha₁₂ hb_le hL ha₁LM hKM hMz hU_sum h_quad h_tail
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

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_root_harmonic_cancel`! -/
theorem exists_totient_fiber_gt_of_smooth_root_harmonic_cancel
    {m a₂ M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (ha₂M : 2 ^ a₂ ≤ M) (hKM : 2 ^ (2 * m + 1 - a₂) ≤ M) (hMz : M * M ≤ z)
    (h_quad : 49152 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_root_harmonic_cancel
      hm ha₂ ha₂M hKM hMz h_quad h_tail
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

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel`! -/
theorem exists_totient_fiber_gt_of_smooth_root_bilinear_harmonic_cancel
    {m a₁ a₂ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : 2 ^ (2 * m + 1 - a₂) ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
      hm ha₁ ha₁₂ hL ha₁LM hKM hMz hU_sum h_quad h_tail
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

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_root_harmonic_cancel`! -/
theorem exists_totient_fiber_gt_of_root_harmonic_cancel
    {m a₂ b M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (ha₂M : 2 ^ a₂ ≤ M) (hKM : min (2 ^ b) (2 ^ (2 * m + 1 - a₂)) ≤ M) (hMz : M * M ≤ z)
    (h_quad : 49152 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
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
    roughCofactorShiftedPrimes_card_ge_of_root_harmonic_cancel
      hm ha₂ hb_le ha₂M hKM hMz h_quad h_tail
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

/-- Pure-`ℕ` Tree-Free Root Bilinear Harmonic-Cancellation theorem for `roughCofactorShiftedPrimes`
with `U_sum` discharged via `le_sum_smooth_rough_inv_of_two_pow_le`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel_nat
    {m a₁ a₂ l₁ b U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (hb_le : b ≤ 2 * m + 1)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : min (2 ^ b) (2 ^ (2 * m + 1 - a₂)) ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
    hm ha₁ ha₁₂ hb_le hL ha₁LM hKM hMz hU_real h_quad h_tail

/-- Pure-`ℕ` Tree-Free Root Bilinear Harmonic-Cancellation theorem for `smoothShiftedPrimes`
with `U_sum` discharged via `le_sum_smooth_rough_inv_of_two_pow_le`! -/
theorem smoothShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel_nat
    {m a₁ a₂ l₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : 2 ^ (2 * m + 1 - a₂) ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact smoothShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel
    hm ha₁ ha₁₂ hL ha₁LM hKM hMz hU_real h_quad h_tail

/-- Pure-`ℕ` direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel_nat`! -/
theorem exists_totient_fiber_gt_of_root_bilinear_harmonic_cancel_nat
    {m a₁ a₂ l₁ b U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : min (2 ^ b) (2 ^ (2 * m + 1 - a₂)) ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact exists_totient_fiber_gt_of_root_bilinear_harmonic_cancel
    hm ha₁ ha₂_ge5 ha₁₂ hb_le ha₂_w hL ha₁LM hKM hMz hU_real h_quad h_tail h_pigeonhole

/-- Pure-`ℕ` direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_root_bilinear_harmonic_cancel_nat`! -/
theorem exists_totient_fiber_gt_of_smooth_root_bilinear_harmonic_cancel_nat
    {m a₁ a₂ l₁ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁)
    (ha₂L : 2 ^ a₂ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hKM : 2 ^ (2 * m + 1 - a₂) ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ a₂ + 2)
    (h_quad : 49152 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans ha₂L
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_two_pow_le ha₁_l ha₂L)
  exact exists_totient_fiber_gt_of_smooth_root_bilinear_harmonic_cancel
    hm ha₁ ha₂_ge5 ha₁₂ hL ha₁LM hKM hMz hU_real h_quad h_tail h_pigeonhole

/-- Helper for `le_sum_smooth_rough_inv_of_le_and_two_pow_le`: generalizes
`le_sum_smooth_rough_inv_of_sum_le` to ANY dyadic exponent `ℓ ≤ a₂` with `2 ^ ℓ ≤ L`
(eliminating `2 ^ a₂ ≤ L`!). -/
lemma le_sum_smooth_rough_inv_of_le_and_sum_le
    {a₁ a₂ ℓ L M₁ : ℕ} (hM₁ : 0 < M₁) (hℓ_a₂ : ℓ ≤ a₂) (hℓL : 2 ^ ℓ ≤ L)
    (hS₁_le :
      (∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ ℓ)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (1 : ℝ) / (k : ℝ)) ≤ (M₁ : ℝ)) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
        u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
    ((ℓ + 2 : ℝ) / (2 * (M₁ : ℝ))) ≤
      ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
  intro U'
  let S₂ := (Finset.Icc 1 (2 ^ ℓ)).filter (fun m => m.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₁ := (Finset.Icc 1 (2 ^ ℓ)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  have hℓ_pow_le : 2 ^ ℓ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) hℓ_a₂
  have hS₂_eq : S₂ = Finset.Icc 1 (2 ^ ℓ) := by
    ext m
    simp only [S₂, Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hm p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, (hp_le.trans hm.2).trans hℓ_pow_le⟩, hp_prime⟩
  have h_harm : (ℓ + 2 : ℝ) / 2 ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    rw [hS₂_eq]
    have h := le_sum_Icc_two_pow_inv ℓ
    linarith
  have h_rev := sum_smooth_inv_le_mul_sum_smooth_rough_inv (2 ^ a₁) (2 ^ a₂) hℓL
  have hU_nonneg : (0 : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have h_mul_le :
      (ℓ + 2 : ℝ) / 2 ≤
        (M₁ : ℝ) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
    calc
      (ℓ + 2 : ℝ) / 2 ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := h_harm
      _ ≤ (∑ k ∈ S₁, (1 : ℝ) / (k : ℝ)) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := h_rev
      _ ≤ (M₁ : ℝ) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
        mul_le_mul_of_nonneg_right hS₁_le hU_nonneg
  rw [div_le_iff₀ (mul_pos zero_lt_two hM₁_pos)]
  linarith

/-- Explicit lower bound on the `(2 ^ a₁, 2 ^ a₂]`-smooth harmonic sum `∑ u' ∈ U'(L), 1 / u'`
for ANY `ℓ ≤ a₂` with `2 ^ ℓ ≤ L` (allowing `L = 2 ^ ℓ ≪ 2 ^ a₂` to be chosen at the Selberg
level of distribution `2 ^ a₁ * L ≤ M` without requiring `2 ^ a₂ ≤ L`!). -/
theorem le_sum_smooth_rough_inv_of_le_and_two_pow_le
    {a₁ a₂ ℓ l₁ L : ℕ} (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂) (hℓL : 2 ^ ℓ ≤ L) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
        u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
    ((ℓ + 2 : ℝ) / (2 * ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ))) ≤
      ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
  have hS₁_le :
      (∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ ℓ)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (1 : ℝ) / (k : ℝ)) ≤ ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ) := by
    let P₁ := ∏ p ∈ primesUpTo (2 ^ a₁), p
    have hP₁_pos : 0 < P₁ :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    have hP₁_pf : P₁.primeFactors = primesUpTo (2 ^ a₁) :=
      Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2
    have h_euler :=
      sum_Icc_filter_primeFactors_subset_inv_le_div_totient
        (2 ^ ℓ) (primesUpTo (2 ^ a₁)) hP₁_pos (le_of_eq hP₁_pf.symm)
    exact h_euler.trans (div_totient_prod_primesUpTo_two_pow_le ha₁_l)
  exact le_sum_smooth_rough_inv_of_le_and_sum_le (Nat.pow_pos (by decide)) hℓ_a₂ hℓL hS₁_le

/-- `hbLM`-Free Bilinear Smooth-Harmonic Selberg Bound at Node `u`:
by bounding `∑ k ∈ K_min, k / φ(k) ^ 2 ≤ 256 * (P₁ / φ(P₁))` via Euler's product
(`sum_Icc_filter_primesUpTo_div_totient_sq_le_mul_div_totient`) and factoring BOTH copies of
`∑ m ∈ S₂(M), 1 / m` in the Selberg denominator as `((j + 2) / 2) * ∑ u' ∈ U'(L), 1 / u'`,
this theorem completely eliminates the level-of-distribution hypothesis `min (x / (u * w)) (x / (u * y₂)) * L ≤ M`
(i.e. eliminates `hbLM : 2 ^ b * L ≤ M`), requiring ONLY `2 ^ j * L ≤ M`! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_hbLM_free_bilinear_selberg
    {x w y₁ y₂ u j L M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hL : 1 ≤ L) (hy₁₂ : y₁ ≤ y₂)
    (hu_rough : Disjoint u.primeFactors (primesUpTo y₁))
    (hjy₁ : 2 ^ j ≤ y₁) (hjLM : 2 ^ j * L ≤ M) (hMz : M * M ≤ z) :
    let P₁ := ∏ q ∈ primesUpTo y₁, q
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo y₁) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
        (((j : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) +
      2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
  intro P₁ U'
  have hy₁_pos : 1 ≤ y₁ := Nat.one_le_two_pow.trans hjy₁
  have hy₂_pos : 1 ≤ y₂ := hy₁_pos.trans hy₁₂
  have hM_pos : 1 ≤ M := (Nat.mul_pos Nat.one_le_two_pow hL).trans_le hjLM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo y₁)
  let S₁_j := (Finset.Icc 1 (2 ^ j)).filter (fun m₁ => m₁.primeFactors ⊆ primesUpTo y₁)
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  have h_eq_nat :=
    sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := y₁) hu hw hy₂_pos
  have h_eq_real :
      (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
        ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) =
      ∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ) := by
    exact_mod_cast h_eq_nat
  rw [h_eq_real]
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h_dyadic_sub : Finset.Icc 1 (2 ^ j) ⊆ S₁_j := by
    intro m hm
    dsimp [S₁_j]
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
    refine ⟨⟨hm1, hmj⟩, ?_⟩
    intro p hp
    unfold primesUpTo
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ≤ m := Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨⟨hp_prime.pos, (hpm.trans hmj).trans hjy₁⟩, hp_prime⟩
  have h_dyadic_le_S₁j : ((j : ℝ) + 2) / 2 ≤ ∑ m₁ ∈ S₁_j, (1 : ℝ) / (m₁ : ℝ) := by
    have h1 : ((j : ℝ) + 2) / 2 = 1 + (j : ℝ) / 2 := by ring
    rw [h1]
    exact (le_sum_Icc_two_pow_inv j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h_dyadic_sub (fun _ _ _ => by positivity))
  have h_copy2 :
      (((j : ℝ) + 2) / 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ≤
        ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    refine (mul_le_mul_of_nonneg_right h_dyadic_le_S₁j hU'_pos.le).trans ?_
    exact mul_sum_smooth_rough_inv_le_sum_smooth_inv hy₁₂ hjLM
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_prod_S₂ :
      (((j : ℝ) + 2) ^ 2 / 4) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 ≤
        (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    have h_sq := pow_le_pow_left₀ (by positivity) h_copy2 2
    linarith [show ((((j : ℝ) + 2) / 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) ^ 2 =
      (((j : ℝ) + 2) ^ 2 / 4) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 by ring]
  have h_term :
      (∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
        ∑ k ∈ K_min,
          ((16 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
              (((j : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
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
          ((((j : ℝ) + 2) ^ 2 / 4) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) ≤
          ((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_prod_S₂ hku_tot_pos.le
    have h_lhs_denom_pos :
        0 < ((k * u).totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) ^ 2 / 4) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) := by positivity
    calc
      4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
          (((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2)
        ≤ 4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
            (((k * u).totient : ℝ) ^ 2 *
              ((((j : ℝ) + 2) ^ 2 / 4) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) h_lhs_denom_pos h_denom_le
      _ = (16 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) := by
          rw [h_tot]
          push_cast
          field_simp [hk_tot_pos.ne', hu_tot_pos.ne', hj_pos.ne', hU'_pos.ne']
          ring
  refine le_trans h_term ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have h_sum_K_le :
        (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤
          256 * ((P₁ : ℝ) / (P₁.totient : ℝ)) :=
      sum_Icc_filter_primesUpTo_div_totient_sq_le_mul_div_totient K y₁
    calc
      (16 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
          (((j : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
          (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2)
        ≤ (16 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (256 * ((P₁ : ℝ) / (P₁.totient : ℝ))) :=
          mul_le_mul_of_nonneg_left h_sum_K_le (by positivity)
      _ = 4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((j : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) := by
          ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h_card_nat : K_min.card ≤ x / (u * w) := by
      have h1 : K_min.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact h1.trans (min_le_left _ _)
    have h_card_real : (K_min.card : ℝ) ≤ (x : ℝ) / ((u : ℝ) * (w : ℝ)) := by
      have h1 : (K_min.card : ℝ) ≤ ((x / (u * w) : ℕ) : ℝ) := by exact_mod_cast h_card_nat
      have h2 : ((x / (u * w) : ℕ) : ℝ) ≤ (x : ℝ) / ((u * w : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h2
      exact h1.trans h2
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((x : ℝ) / ((u : ℝ) * (w : ℝ))) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by ring

/-- `hbLM`-Free Per-Node Remainder Bound:
eliminates `hbLM : 2 ^ b * L ≤ M` completely by using
`sum_roughMultiplierSieveSet_w_mul_le_hbLM_free_bilinear_selberg`! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_half_hbLM_free_bilinear
    {m a₁ a₂ b B R_u M₁ U_sum L M z u : ℕ}
    (ha₁₂ : a₁ ≤ a₂)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ (R_u : ℝ))
    (h_quad : 16384 * M₁ * B * R_u ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * B * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    let x := 2 ^ (2 * m + 1)
    let w := 2 ^ (2 * m + 1 - b)
    (B : ℝ) * (u : ℝ) *
      (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
      (x : ℝ) / 2 := by
  intro x w
  let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
  let U' := (Finset.Icc 1 L).filter
    (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
      u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have h_sel :=
    sum_roughMultiplierSieveSet_w_mul_le_hbLM_free_bilinear_selberg
      (x := x) (w := w) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂) (j := a₁)
      hu_pos hw_pos hL hy₁₂ hu_rough le_rfl ha₁LM hMz
  dsimp at h_sel
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hu_real_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h_denom_pos : 0 < ((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 := by
    positivity
  have h_quad_real :
      16384 * (M₁ : ℝ) * (B : ℝ) * (R_u : ℝ) ≤
        ((a₁ : ℝ) + 2) ^ 2 * (U_sum : ℝ) ^ 2 := by
    exact_mod_cast h_quad
  have hU_sq : (U_sum : ℝ) ^ 2 ≤ (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hU_sum 2
  have hR_nonneg : (0 : ℝ) ≤ ((u : ℝ) / (u.totient : ℝ)) ^ 2 := by positivity
  have hP₁_nonneg : (0 : ℝ) ≤ (P₁ : ℝ) / (P₁.totient : ℝ) := by positivity
  have h_quad_u :
      16384 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤
        ((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 := by
    calc
      16384 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2
        ≤ 16384 * (M₁ : ℝ) * (B : ℝ) * (R_u : ℝ) := by
          have h1 :
              16384 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (B : ℝ) ≤
                16384 * (M₁ : ℝ) * (B : ℝ) := by
            have := mul_le_mul_of_nonneg_right hP₁_le (by positivity : (0 : ℝ) ≤ (B : ℝ))
            linarith
          exact mul_le_mul h1 hR_u hR_nonneg (by positivity)
      _ ≤ ((a₁ : ℝ) + 2) ^ 2 * (U_sum : ℝ) ^ 2 := h_quad_real
      _ ≤ ((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hU_sq (by positivity)
  have h_u_main :
      (B : ℝ) * (u : ℝ) *
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
          (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) ≤ (x : ℝ) / 4 := by
    have h_rewrite :
        (B : ℝ) * (u : ℝ) *
          (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) =
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (B : ℝ) * ((u : ℝ) / (u.totient : ℝ)) ^ 2 * (x : ℝ)) /
          (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) := by
      ring
    rw [h_rewrite, div_le_div_iff₀ h_denom_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_quad_u hx_pos.le
    linarith
  have h_u_err :
      (B : ℝ) * (u : ℝ) *
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) ≤ (x : ℝ) / 4 := by
    have hw_real_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
    have h_cancel :
        (B : ℝ) * (u : ℝ) *
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) =
        (2 * (B : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by
      field_simp [hu_real_pos.ne', hw_real_pos.ne']
    rw [h_cancel, div_le_div_iff₀ hw_real_pos (by positivity)]
    have h_tail_real : 8 * (B : ℝ) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by
      exact_mod_cast h_tail
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left h_sel (by positivity : (0 : ℝ) ≤ (B : ℝ) * (u : ℝ))
  linarith [h1, h_u_main, h_u_err]

/-- `hbLM`-Free Sub-Critical Active-Child Window Bilinear Buchstab Tree Induction:
combines `sum_roughMultiplierSieveSet_w_mul_le_half_hbLM_free_bilinear` with active-child
decoupling (`36 * (b - a₁) ≤ a₁ + 2`), completely eliminating `hbLM : 2 ^ b * L ≤ M`, `t`, `d`,
`4 ^ t`, and `(18 * d + 1) ^ t` simultaneously! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_hbLM_free_bilinear
    (t : ℕ) {m a₁ a₂ b y₀ B M₁ U_sum L M z u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / 2)
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad : 16384 * M₁ * (2 * B) * 9 ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * (2 * B) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing u y₀ with
  | zero =>
    rw [zero_mul, pow_zero, mul_one] at h_reach
    have h_eq :
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ =
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
      roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth
    rw [h_eq]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_ge : 2 ^ b ≤ u
    · have h_eq :
          roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
            (2 ^ (2 * m + 1 - b)) u y₀ =
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
        roughCofactorMultiplierSieveSum_eq_of_le
          hy₁ hy₁₂ Nat.one_le_two_pow h_ge hxz hu_smooth
      rw [h_eq]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_ge
      have hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ ((9 : ℕ) : ℝ) := by
        simpa using div_totient_sq_le_nine_of_disjoint_primesUpTo hu_pos hu_le_b hb_pow hu_rough
      let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      let G := fun u' y₀' =>
        roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y₀'
      let RHS := fun u' y₀' =>
        ∑ k ∈ K, (roughMultiplierSieveSet x 0 y₀' (k * u')).card
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have h2B : 1 ≤ 2 * B := by omega
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_hbLM_free_bilinear
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          ha₁₂ hL ha₁LM hMz hM₁_pos hP₁_le hU_sum h2B hu_pos hu_rough hR_u h_quad h_tail
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                (x : ℝ) * (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        by_cases hpb : p ≤ 2 ^ b
        · rw [if_pos hpb]
          have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
          have hp1_le : p - 1 ≤ 2 ^ a₂ := by
            have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
            omega
          have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
            calc
              2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
              _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                  rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
              _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
              _ ≤ (u * p) * 2 ^ (t * a₁) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
          have h_ih :=
            ih hp1_ge hp1_le hup_pos hup_odd hup_rough hup_smooth h_reach_up
          have h_ih_real :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) + (x : ℝ) := by
            exact_mod_cast h_ih
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have h_diff :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
                (x : ℝ) := by
            linarith
          have h_div_le := div_le_div_of_nonneg_right h_diff hp_pos.le
          have h_factor :
              (2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
                (p : ℝ) =
              2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
            field_simp [hp_pos.ne']
          have h_rhs_eq : (x : ℝ) / (p : ℝ) = (x : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div]
          linarith [h_div_le, h_factor, h_rhs_eq]
        · rw [if_neg hpb, mul_zero, add_zero]
          have hup_ge_b : 2 ^ b ≤ u * p :=
            (Nat.le_of_not_ge hpb).trans (Nat.le_mul_of_pos_left p hu_pos)
          have h_eq : RHS (u * p) (p - 1) = G (u * p) (p - 1) :=
            (roughCofactorMultiplierSieveSum_eq_of_le
              hy₁ hy₁₂ Nat.one_le_two_pow hup_ge_b hxz hup_smooth).symm
          rw [h_eq]
      have h_sub_sdiff :
          P_sdiff.filter (fun p => p ≤ 2 ^ b) ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_sdiff, hpb⟩
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun h_a₁ => hp_not_y₀ (primesUpTo_mono hy₀_ge h_a₁)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpb⟩, hp_prime⟩
      have h_inv_sdiff :
          (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (1 : ℝ) / 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              (x : ℝ) / 2 := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            (x : ℝ) * (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (x : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity : (0 : ℝ) ≤ (x : ℝ))
          linarith
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (x : ℝ) / 2 := by
        have h_cast : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `hbLM`-Free, `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `(b + 1)`-Free
Bilinear Buchstab Tree theorem for `roughCofactorShiftedPrimes` on a sub-critical active-child
window `36 * (b - a₁) ≤ a₁ + 2`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear
    {m a₁ a₂ b M₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 1769472 * M₁ * (m + 1) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_half_of_subcritical h_win
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (b * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right b ha₁)
  have h_quad' : 16384 * M₁ * (2 * (6 * (m + 1))) * 9 ≤ (a₁ + 2) ^ 2 * U_sum ^ 2 := by
    linarith
  have h_tail' : 8 * (2 * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    linarith
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_hbLM_free_bilinear
      b ha₁ le_rfl hy₁₂ ha₁₂ hb_le hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_sum h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) h_reach_pow h_quad' h_tail'
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `hbLM`-Free, `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `(b + 1)`-Free
Bilinear Buchstab Tree theorem for `smoothShiftedPrimes` on a sub-critical active-child window
`36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2`! -/
theorem smoothShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear
    {m a₁ a₂ M₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 1769472 * M₁ * (m + 1) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear
      hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_sum h_win h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Pure-`ℕ` `hbLM`-Free Sub-Critical Window Bilinear Buchstab Tree theorem for
`roughCofactorShiftedPrimes` with `U_sum` discharged at ANY `2 ^ ℓ ≤ L` (`ℓ ≤ a₂`) via
`le_sum_smooth_rough_inv_of_le_and_two_pow_le`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear_nat
    {m a₁ a₂ ℓ l₁ b U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 1769472 * 3 ^ (36 * (l₁ + 1)) * (m + 1) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans hℓL
  have hM₁_pos : 1 ≤ 3 ^ (36 * (l₁ + 1)) := Nat.one_le_pow _ 3 (by decide)
  have hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_pow_le ha₁_l
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_le_and_two_pow_le ha₁_l hℓ_a₂ hℓL)
  exact roughCofactorShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear
    hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_real h_win h_quad h_tail

/-- Pure-`ℕ` `hbLM`-Free Sub-Critical Window Bilinear Buchstab Tree theorem for
`smoothShiftedPrimes` with `U_sum` discharged at ANY `2 ^ ℓ ≤ L` (`ℓ ≤ a₂`) via
`le_sum_smooth_rough_inv_of_le_and_two_pow_le`! -/
theorem smoothShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear_nat
    {m a₁ a₂ ℓ l₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 1769472 * 3 ^ (36 * (l₁ + 1)) * (m + 1) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans hℓL
  have hM₁_pos : 1 ≤ 3 ^ (36 * (l₁ + 1)) := Nat.one_le_pow _ 3 (by decide)
  have hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_pow_le ha₁_l
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_le_and_two_pow_le ha₁_l hℓ_a₂ hℓL)
  exact smoothShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear
    hm ha₁ ha₁₂ hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_real h_win h_quad h_tail

/-- Pure-`ℕ` direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_subcritical_window_hbLM_free_bilinear_nat
    {m a₁ a₂ ℓ l₁ b U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 1769472 * 3 ^ (36 * (l₁ + 1)) * (m + 1) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear_nat
      hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_le hb_pow hℓL ha₁LM hMz hU_sum h_win h_quad h_tail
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

/-- Pure-`ℕ` direct totient-fiber lower bound from
`smoothShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_smooth_subcritical_window_hbLM_free_bilinear_nat
    {m a₁ a₂ ℓ l₁ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 1769472 * 3 ^ (36 * (l₁ + 1)) * (m + 1) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 96 * (m + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_subcritical_window_hbLM_free_bilinear_nat
      hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_pow hℓL ha₁LM hMz hU_sum h_win h_quad h_tail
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

/-- General Depth-`t` `hbLM`-Free, `4 ^ t`-Free (in both conclusion and `h_quad`!), Active-Child
Decoupled Bilinear Buchstab Tree Induction:
combines `sum_roughMultiplierSieveSet_w_mul_le_half_hbLM_free_bilinear`, uniform totient bound
`div_totient_sq_le_nine_of_disjoint_primesUpTo` (`b ≤ 2 ^ a₁`), and active-child decoupling
(`p ≤ 2 ^ b`), completely eliminating `hbLM : 2 ^ b * L ≤ M`, `4 ^ t`, and `a₂ ≤ 2 ^ d * a₁`! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_hbLM_free_bilinear
    (t : ℕ) {m a₁ a₂ b y₀ d B M₁ U_sum L M z u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (ha₁₂ : a₁ ≤ a₂) (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d)
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ 18 * (d : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad : 16384 * M₁ * ((18 * d + 1) ^ t * B) * 9 ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * B) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing u y₀ B with
  | zero =>
    rw [zero_mul, pow_zero, mul_one] at h_reach
    have h_eq :
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ =
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
      roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth
    rw [h_eq]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_ge : 2 ^ b ≤ u
    · have h_eq :
          roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
            (2 ^ (2 * m + 1 - b)) u y₀ =
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
        roughCofactorMultiplierSieveSum_eq_of_le
          hy₁ hy₁₂ Nat.one_le_two_pow h_ge hxz hu_smooth
      rw [h_eq]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_ge
      have hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ ((9 : ℕ) : ℝ) := by
        simpa using div_totient_sq_le_nine_of_disjoint_primesUpTo hu_pos hu_le_b hb_pow hu_rough
      let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      let G := fun u' y₀' =>
        roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y₀'
      let RHS := fun u' y₀' =>
        ∑ k ∈ K, (roughMultiplierSieveSet x 0 y₀' (k * u')).card
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have hB' : 1 ≤ (18 * d + 1) * B := Nat.mul_pos (by omega) hB
      have h_pow_t : 1 ≤ (18 * d + 1) ^ t := Nat.one_le_pow t (18 * d + 1) (by omega)
      have hB'_le : (18 * d + 1) * B ≤ (18 * d + 1) ^ (t + 1) * B := by
        rw [_root_.pow_succ']
        exact Nat.mul_le_mul_right B
          (Nat.le_mul_of_pos_right (18 * d + 1) h_pow_t)
      have h_quad₀ : 16384 * M₁ * ((18 * d + 1) * B) * 9 ≤ (a₁ + 2) ^ 2 * U_sum ^ 2 := by
        refine le_trans ?_ h_quad
        exact Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left (16384 * M₁) hB'_le)
      have h_tail₀ : 8 * ((18 * d + 1) * B) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
        refine le_trans ?_ h_tail
        exact Nat.mul_le_mul_right (z ^ 4) (Nat.mul_le_mul_left 8 hB'_le)
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_hbLM_free_bilinear
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          ha₁₂ hL ha₁LM hMz hM₁_pos hP₁_le hU_sum hB' hu_pos hu_rough hR_u h_quad₀ h_tail₀
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                ((x : ℝ) / (18 * (d : ℝ) + 1)) * (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        by_cases hpb : p ≤ 2 ^ b
        · rw [if_pos hpb]
          have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
          have hp1_le : p - 1 ≤ 2 ^ a₂ := by
            have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
            omega
          have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
            calc
              2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
              _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                  rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
              _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
              _ ≤ (u * p) * 2 ^ (t * a₁) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
          have h_pow_B : (18 * d + 1) ^ t * ((18 * d + 1) * B) = (18 * d + 1) ^ (t + 1) * B := by
            rw [_root_.pow_succ']
            ring
          have h_quad' :
              16384 * M₁ * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) * 9 ≤
                (a₁ + 2) ^ 2 * U_sum ^ 2 := by
            rw [h_pow_B]
            exact h_quad
          have h_tail' :
              8 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
            rw [h_pow_B]
            exact h_tail
          have h_ih :=
            ih hp1_ge hp1_le hB' hup_pos hup_odd hup_rough hup_smooth h_reach_up h_quad' h_tail'
          have h_ih_real :
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
                2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) +
                  (x : ℝ) := by
            exact_mod_cast h_ih
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
          have h_div_pos : (0 : ℝ) < (18 * (d : ℝ) + 1) * (p : ℝ) := mul_pos hd1_pos hp_pos
          have h_diff :
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
                (x : ℝ) := by
            linarith
          have h_div_le := div_le_div_of_nonneg_right h_diff h_div_pos.le
          have h_factor :
              (2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
                ((18 * (d : ℝ) + 1) * (p : ℝ)) =
              2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
            field_simp [hd1_pos.ne', hp_pos.ne']
          have h_rhs_eq :
              (x : ℝ) / ((18 * (d : ℝ) + 1) * (p : ℝ)) =
                ((x : ℝ) / (18 * (d : ℝ) + 1)) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div, div_div]
          linarith [h_div_le, h_factor, h_rhs_eq]
        · rw [if_neg hpb, mul_zero, add_zero]
          have hup_ge_b : 2 ^ b ≤ u * p :=
            (Nat.le_of_not_ge hpb).trans (Nat.le_mul_of_pos_left p hu_pos)
          have h_eq : RHS (u * p) (p - 1) = G (u * p) (p - 1) :=
            (roughCofactorMultiplierSieveSum_eq_of_le
              hy₁ hy₁₂ Nat.one_le_two_pow hup_ge_b hxz hup_smooth).symm
          rw [h_eq]
      have h_sub_sdiff :
          P_sdiff.filter (fun p => p ≤ 2 ^ b) ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_sdiff, hpb⟩
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun h_a₁ => hp_not_y₀ (primesUpTo_mono hy₀_ge h_a₁)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpb⟩, hp_prime⟩
      have h_inv_sdiff :
          (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ 18 * (d : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            ((x : ℝ) / (18 * (d : ℝ) + 1)) *
              (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
          calc
            ((x : ℝ) / (18 * (d : ℝ) + 1)) *
                (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0))
              ≤ ((x : ℝ) / (18 * (d : ℝ) + 1)) * (18 * (d : ℝ)) :=
                mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity)
            _ = ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by ring
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hd1_pos]
        have h_cast : (((18 * d + 1) * B : ℕ) : ℝ) = (18 * (d : ℝ) + 1) * (B : ℝ) := by
          push_cast
          ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_sum_frac :
          (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) +
            ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) = (x : ℝ) := by
        have hd1_ne : (18 * (d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hd1_ne]
        ring
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div, h_sum_frac]
      exact_mod_cast h_goal_real

/-- General Depth-`t` `hbLM`-Free, `4 ^ t`-Free, Active-Child Decoupled Bilinear Buchstab Tree
theorem for `roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear
    (t : ℕ) {m a₁ a₂ b d M₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d) (hb_d : b ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad : 147456 * M₁ * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_mul_of_le_two_pow_mul hb_d
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (t * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) h_reach
  have h_quad' :
      16384 * M₁ * ((18 * d + 1) ^ t * (6 * (m + 1))) * 9 ≤ (a₁ + 2) ^ 2 * U_sum ^ 2 := by
    linarith
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_hbLM_free_bilinear
      t ha₁ le_rfl hy₁₂ ha₁₂ hb_le hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_sum hd_pos h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) h_reach_pow h_quad' h_tail
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- General Depth-`t` `hbLM`-Free, `4 ^ t`-Free, Active-Child Decoupled Bilinear Buchstab Tree
theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear
    (t : ℕ) {m a₁ a₂ d M₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hL : 1 ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hM₁_pos : 1 ≤ M₁)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (hd_pos : 1 ≤ d) (hb_d : 2 * m + 1 - a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad : 147456 * M₁ * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear
      t hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_sum hd_pos hb_d h_reach h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Pure-`ℕ` General Depth-`t` `hbLM`-Free, `4 ^ t`-Free Bilinear Buchstab Tree theorem for
`roughCofactorShiftedPrimes` with `U_sum` discharged at ANY `2 ^ ℓ ≤ L` (`ℓ ≤ a₂`)! -/
theorem roughCofactorShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear_nat
    (t : ℕ) {m a₁ a₂ ℓ l₁ b d U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (hd_pos : 1 ≤ d) (hb_d : b ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      147456 * 3 ^ (36 * (l₁ + 1)) * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤
        (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans hℓL
  have hM₁_pos : 1 ≤ 3 ^ (36 * (l₁ + 1)) := Nat.one_le_pow _ 3 (by decide)
  have hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_pow_le ha₁_l
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_le_and_two_pow_le ha₁_l hℓ_a₂ hℓL)
  exact roughCofactorShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear
    t hm ha₁ ha₁₂ hb_le hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_real hd_pos hb_d h_reach h_quad h_tail

/-- Pure-`ℕ` General Depth-`t` `hbLM`-Free, `4 ^ t`-Free Bilinear Buchstab Tree theorem for
`smoothShiftedPrimes` with `U_sum` discharged at ANY `2 ^ ℓ ≤ L` (`ℓ ≤ a₂`)! -/
theorem smoothShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear_nat
    (t : ℕ) {m a₁ a₂ ℓ l₁ d U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (hd_pos : 1 ≤ d) (hb_d : 2 * m + 1 - a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      147456 * 3 ^ (36 * (l₁ + 1)) * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤
        (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans hℓL
  have hM₁_pos : 1 ≤ 3 ^ (36 * (l₁ + 1)) := Nat.one_le_pow _ 3 (by decide)
  have hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      (P₁ : ℝ) / (P₁.totient : ℝ) ≤ ((3 ^ (36 * (l₁ + 1)) : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_pow_le ha₁_l
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_le_and_two_pow_le ha₁_l hℓ_a₂ hℓL)
  exact smoothShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear
    t hm ha₁ ha₁₂ hb_pow hL ha₁LM hMz hM₁_pos hP₁_le hU_real hd_pos hb_d h_reach h_quad h_tail

/-- Pure-`ℕ` direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_additive_tree_hbLM_free_bilinear_nat
    (t : ℕ) {m a₁ a₂ ℓ l₁ b d U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (hd_pos : 1 ≤ d) (hb_d : b ≤ 2 ^ d * a₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      147456 * 3 ^ (36 * (l₁ + 1)) * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤
        (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear_nat
      t hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_le hb_pow hℓL ha₁LM hMz hU_sum hd_pos hb_d h_reach h_quad h_tail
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

/-- Pure-`ℕ` direct totient-fiber lower bound from
`smoothShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear_nat`! -/
theorem exists_totient_fiber_gt_of_smooth_additive_tree_hbLM_free_bilinear_nat
    (t : ℕ) {m a₁ a₂ ℓ l₁ d U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁₂ : a₁ ≤ a₂) (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hℓL : 2 ^ ℓ ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (hd_pos : 1 ≤ d) (hb_d : 2 * m + 1 - a₂ ≤ 2 ^ d * a₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      147456 * 3 ^ (36 * (l₁ + 1)) * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤
        (a₁ + 2) ^ 2 * U_sum ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) * z ^ 4 ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_additive_tree_hbLM_free_bilinear_nat
      t hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_pow hℓL ha₁LM hMz hU_sum hd_pos hb_d h_reach h_quad h_tail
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

/-- Sub-Critical Active-Child Window Euler-Product Buchstab Tree Induction:
combines `sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free` with active-child
decoupling (`36 * (b - a₁) ≤ a₁ + 2`) and `div_totient_sq_le_nine_of_disjoint_primesUpTo` (`b ≤ 2 ^ a₁`),
eliminating `t`, `d`, `4 ^ t`, `(18 * d + 1) ^ t`, `U_sum`, `L`, `M`, and `z` simultaneously! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_euler_free
    (t : ℕ) {m a₁ a₂ b y₀ B M₁ u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hP₁ :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ (1 : ℝ) / 2)
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad : 1327104 * (2 * B) * 9 * M₁ ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * (2 * B) ≤ 2 ^ (a₂ / 9)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing u y₀ with
  | zero =>
    rw [zero_mul, pow_zero, mul_one] at h_reach
    have h_eq :
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ =
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
      roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth
    rw [h_eq]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_ge : 2 ^ b ≤ u
    · have h_eq :
          roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
            (2 ^ (2 * m + 1 - b)) u y₀ =
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
        roughCofactorMultiplierSieveSum_eq_of_le
          hy₁ hy₁₂ Nat.one_le_two_pow h_ge hxz hu_smooth
      rw [h_eq]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_ge
      have hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ ((9 : ℕ) : ℝ) := by
        simpa using div_totient_sq_le_nine_of_disjoint_primesUpTo hu_pos hu_le_b hb_pow hu_rough
      let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      let G := fun u' y₀' =>
        roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y₀'
      let RHS := fun u' y₀' =>
        ∑ k ∈ K, (roughMultiplierSieveSet x 0 y₀' (k * u')).card
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have h2B : 1 ≤ 2 * B := by omega
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          hP₁ h2B hu_pos hu_rough hR_u h_quad h_tail
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                (x : ℝ) * (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        by_cases hpb : p ≤ 2 ^ b
        · rw [if_pos hpb]
          have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
          have hp1_le : p - 1 ≤ 2 ^ a₂ := by
            have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
            omega
          have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
            calc
              2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
              _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                  rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
              _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
              _ ≤ (u * p) * 2 ^ (t * a₁) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
          have h_ih :=
            ih hp1_ge hp1_le hup_pos hup_odd hup_rough hup_smooth h_reach_up
          have h_ih_real :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) + (x : ℝ) := by
            exact_mod_cast h_ih
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have h_diff :
              2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
                (x : ℝ) := by
            linarith
          have h_div_le := div_le_div_of_nonneg_right h_diff hp_pos.le
          have h_factor :
              (2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
                (p : ℝ) =
              2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
            field_simp [hp_pos.ne']
          have h_rhs_eq : (x : ℝ) / (p : ℝ) = (x : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div]
          linarith [h_div_le, h_factor, h_rhs_eq]
        · rw [if_neg hpb, mul_zero, add_zero]
          have hup_ge_b : 2 ^ b ≤ u * p :=
            (Nat.le_of_not_ge hpb).trans (Nat.le_mul_of_pos_left p hu_pos)
          have h_eq : RHS (u * p) (p - 1) = G (u * p) (p - 1) :=
            (roughCofactorMultiplierSieveSum_eq_of_le
              hy₁ hy₁₂ Nat.one_le_two_pow hup_ge_b hxz hup_smooth).symm
          rw [h_eq]
      have h_sub_sdiff :
          P_sdiff.filter (fun p => p ≤ 2 ^ b) ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_sdiff, hpb⟩
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun h_a₁ => hp_not_y₀ (primesUpTo_mono hy₀_ge h_a₁)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpb⟩, hp_prime⟩
      have h_inv_sdiff :
          (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (1 : ℝ) / 2 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              (x : ℝ) / 2 := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            (x : ℝ) * (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ (x : ℝ) / 2 := by
          have := mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity : (0 : ℝ) ≤ (x : ℝ))
          linarith
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (x : ℝ) / 2 := by
        have h_cast : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `(b + 1)`-Free, `U_sum`-Free
Euler-Product Buchstab Tree theorem for `roughCofactorShiftedPrimes` on a sub-critical active-child
window `36 * (b - a₁) ≤ a₁ + 2`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_subcritical_window_euler_free
    {m a₁ a₂ b l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 143327232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 96 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_half_of_subcritical h_win
  have hP₁ := div_totient_prod_primesUpTo_two_pow_le hal₁
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (b * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right b ha₁)
  have h_quad' : 1327104 * (2 * (6 * (m + 1))) * 9 * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2 := by
    calc
      1327104 * (2 * (6 * (m + 1))) * 9 * 3 ^ (36 * (l₁ + 1))
        = 143327232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) := by ring
      _ ≤ (a₂ + 2) ^ 2 := h_quad
  have h_tail' : 8 * (2 * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9) := by
    linarith
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_subcritical_euler_free
      b ha₁ le_rfl hy₁₂ hb_le hb_pow hP₁ h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) h_reach_pow h_quad' h_tail'
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `(b + 1)`-Free, `U_sum`-Free
Euler-Product Buchstab Tree theorem for `smoothShiftedPrimes` on a sub-critical active-child
window `36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2`! -/
theorem smoothShiftedPrimes_card_ge_of_subcritical_window_euler_free
    {m a₁ a₂ l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 143327232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 96 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_euler_free
      hm ha₁ ha₁₂ hb_le hb_pow hal₁ h_win h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_subcritical_window_euler_free`! -/
theorem exists_totient_fiber_gt_of_subcritical_window_euler_free
    {m a₁ a₂ b l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 143327232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 96 * (m + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_subcritical_window_euler_free
      hm ha₁ ha₁₂ hb_le hb_pow hal₁ h_win h_quad h_tail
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

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_subcritical_window_euler_free`! -/
theorem exists_totient_fiber_gt_of_smooth_subcritical_window_euler_free
    {m a₁ a₂ l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 143327232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 96 * (m + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_subcritical_window_euler_free
      hm ha₁ ha₁₂ hb_pow hal₁ h_win h_quad h_tail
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

/-- General Depth-`t` Active-Child Decoupled (`b ≤ 2 ^ d * a₁`) and `4 ^ t`-Free (`b ≤ 2 ^ a₁`)
Euler-Product Buchstab Tree Induction:
combines `sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free` with active-child decoupling
(`p ≤ 2 ^ b`) and `div_totient_sq_le_nine_of_disjoint_primesUpTo` (`b ≤ 2 ^ a₁`),
completely eliminating `4 ^ t` from both conclusion and `h_quad`, decoupling `a₂` from `d`,
and eliminating `L, M, z, U_sum`! -/
theorem sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_active_euler_free
    (t : ℕ) {m a₁ a₂ b y₀ d B M₁ u : ℕ}
    (ha₁ : 1 ≤ a₁)
    (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hP₁ :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (hd_pos : 1 ≤ d)
    (h_inv :
      (∑ p ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (p : ℝ)) ≤ 18 * (d : ℝ))
    (hB : 1 ≤ B) (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ a₁)))
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁))
    (h_quad : 1327104 * ((18 * d + 1) ^ t * B) * 9 * M₁ ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * B) ≤ 2 ^ (a₂ / 9)) :
    2 * B * u *
      (∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
        (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
        (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card) ≤
      2 * B * u *
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ +
        2 ^ (2 * m + 1) := by
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  have hxz : 2 ^ (2 * m + 1) / 2 ^ b ≤ 2 ^ (2 * m + 1 - b) :=
    le_of_eq (Nat.pow_div hb_le (by decide))
  induction t generalizing y₀ B u with
  | zero =>
    rw [zero_mul, pow_zero, mul_one] at h_reach
    have h_eq :
        roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
          (2 ^ (2 * m + 1 - b)) u y₀ =
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
      roughCofactorMultiplierSieveSum_eq_of_le
        hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth
    rw [h_eq]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_ge : 2 ^ b ≤ u
    · have h_eq :
          roughCofactorMultiplierSieveSum (2 ^ (2 * m + 1)) (2 ^ a₁) (2 ^ a₂)
            (2 ^ (2 * m + 1 - b)) u y₀ =
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 y₀ (k * u)).card :=
        roughCofactorMultiplierSieveSum_eq_of_le
          hy₁ hy₁₂ Nat.one_le_two_pow h_ge hxz hu_smooth
      rw [h_eq]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_ge
      have hR_u : ((u : ℝ) / (u.totient : ℝ)) ^ 2 ≤ (9 : ℝ) :=
        div_totient_sq_le_nine_of_disjoint_primesUpTo hu_pos hu_le_b hb_pow hu_rough
      let x := 2 ^ (2 * m + 1)
      let w := 2 ^ (2 * m + 1 - b)
      let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
      let RHS := fun u' y' => ∑ k ∈ K, (roughMultiplierSieveSet x 0 y' (k * u')).card
      let G := fun u' y' => roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y'
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      have h2x : 2 * x = 2 ^ (2 * m + 2) := by
        dsimp [x]
        rw [← _root_.pow_succ']
      have hw_pos : 1 ≤ w := Nat.one_le_two_pow
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [h2x, Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have hB' : 1 ≤ (18 * d + 1) * B := Nat.mul_pos (by omega) hB
      have h_pow_t : 1 ≤ (18 * d + 1) ^ t := Nat.one_le_pow t (18 * d + 1) (by omega)
      have hB'_le : (18 * d + 1) * B ≤ (18 * d + 1) ^ (t + 1) * B := by
        rw [_root_.pow_succ']
        exact Nat.mul_le_mul_right B
          (Nat.le_mul_of_pos_right (18 * d + 1) h_pow_t)
      have h_quad₀ : 1327104 * ((18 * d + 1) * B) * 9 * M₁ ≤ (a₂ + 2) ^ 2 := by
        refine le_trans ?_ h_quad
        exact Nat.mul_le_mul_right M₁
          (Nat.mul_le_mul_right 9 (Nat.mul_le_mul_left 1327104 hB'_le))
      have h_tail₀ : 8 * ((18 * d + 1) * B) ≤ 2 ^ (a₂ / 9) :=
        (Nat.mul_le_mul_left 8 hB'_le).trans h_tail
      have h_rem_half :=
        sum_roughMultiplierSieveSet_w_mul_le_half_trunc_euler_free
          (m := m) (a₁ := a₁) (a₂ := a₂) (b := b)
          hP₁ hB' hu_pos hu_rough hR_u h_quad₀ h_tail₀
      dsimp at h_rem_half
      have h_child_real :
          ∀ p ∈ P_sdiff,
            2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) ≤
              2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) +
                ((x : ℝ) / (18 * (d : ℝ) + 1)) * (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0) := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hp_not_a₁ : p ∉ primesUpTo (2 ^ a₁) := by
          intro h_in
          unfold primesUpTo at h_in
          have hp_le_a₁ : p ≤ 2 ^ a₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h_in).1).2
          omega
        have hup_rough : Disjoint (u * p).primeFactors (primesUpTo (2 ^ a₁)) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨hu_rough, hp_not_a₁⟩
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        by_cases hpb : p ≤ 2 ^ b
        · rw [if_pos hpb]
          have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
          have hp1_le : p - 1 ≤ 2 ^ a₂ := by
            have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
            omega
          have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
            calc
              2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
              _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                  rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
              _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
              _ ≤ (u * p) * 2 ^ (t * a₁) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
          have h_pow_B : (18 * d + 1) ^ t * ((18 * d + 1) * B) = (18 * d + 1) ^ (t + 1) * B := by
            rw [_root_.pow_succ']
            ring
          have h_quad' :
              1327104 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) * 9 * M₁ ≤ (a₂ + 2) ^ 2 := by
            rw [h_pow_B]
            exact h_quad
          have h_tail' :
              8 * ((18 * d + 1) ^ t * ((18 * d + 1) * B)) ≤ 2 ^ (a₂ / 9) := by
            rw [h_pow_B]
            exact h_tail
          have h_ih :=
            ih hp1_ge hp1_le hB' hup_pos hup_odd hup_rough hup_smooth h_reach_up h_quad' h_tail'
          have h_ih_real :
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) ≤
                2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) +
                  (x : ℝ) := by
            exact_mod_cast h_ih
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
          have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
          have h_div_pos : (0 : ℝ) < (18 * (d : ℝ) + 1) * (p : ℝ) := mul_pos hd1_pos hp_pos
          have h_diff :
              2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ) ≤
                (x : ℝ) := by
            linarith
          have h_div_le := div_le_div_of_nonneg_right h_diff h_div_pos.le
          have h_factor :
              (2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (RHS (u * p) (p - 1) : ℝ) -
                2 * ((18 * (d : ℝ) + 1) * (B : ℝ)) * ((u : ℝ) * (p : ℝ)) * (G (u * p) (p - 1) : ℝ)) /
                ((18 * (d : ℝ) + 1) * (p : ℝ)) =
              2 * (B : ℝ) * (u : ℝ) * (RHS (u * p) (p - 1) : ℝ) -
                2 * (B : ℝ) * (u : ℝ) * (G (u * p) (p - 1) : ℝ) := by
            field_simp [hd1_pos.ne', hp_pos.ne']
          have h_rhs_eq :
              (x : ℝ) / ((18 * (d : ℝ) + 1) * (p : ℝ)) =
                ((x : ℝ) / (18 * (d : ℝ) + 1)) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div, div_div]
          linarith [h_div_le, h_factor, h_rhs_eq]
        · rw [if_neg hpb, mul_zero, add_zero]
          have hup_ge_b : 2 ^ b ≤ u * p :=
            (Nat.le_of_not_ge hpb).trans (Nat.le_mul_of_pos_left p hu_pos)
          have h_eq : RHS (u * p) (p - 1) = G (u * p) (p - 1) :=
            (roughCofactorMultiplierSieveSum_eq_of_le
              hy₁ hy₁₂ Nat.one_le_two_pow hup_ge_b hxz hup_smooth).symm
          rw [h_eq]
      have h_sub_sdiff :
          P_sdiff.filter (fun p => p ≤ 2 ^ b) ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_sdiff, hpb⟩
        rcases Finset.mem_sdiff.mp hp_sdiff with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        refine Finset.mem_sdiff.mpr ⟨?_, fun h_a₁ => hp_not_y₀ (primesUpTo_mono hy₀_ge h_a₁)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpb⟩, hp_prime⟩
      have h_inv_sdiff :
          (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤ 18 * (d : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_sdiff (fun _ _ _ => by positivity)).trans h_inv
      have h_sum_children :
          2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) ≤
            2 * (B : ℝ) * (u : ℝ) * (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) +
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have h_sum_le := Finset.sum_le_sum h_child_real
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le
        have h_err_le :
            ((x : ℝ) / (18 * (d : ℝ) + 1)) *
              (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0)) ≤
              ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
          calc
            ((x : ℝ) / (18 * (d : ℝ) + 1)) *
                (∑ p ∈ P_sdiff, (if p ≤ 2 ^ b then (1 : ℝ) / (p : ℝ) else 0))
              ≤ ((x : ℝ) / (18 * (d : ℝ) + 1)) * (18 * (d : ℝ)) :=
                mul_le_mul_of_nonneg_left h_inv_sdiff (by positivity)
            _ = ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) := by ring
        linarith
      have h_rem_div :
          2 * (B : ℝ) * (u : ℝ) *
            (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
            (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) := by
        have hd1_pos : (0 : ℝ) < 18 * (d : ℝ) + 1 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hd1_pos]
        have h_cast : (((18 * d + 1) * B : ℕ) : ℝ) = (18 * (d : ℝ) + 1) * (B : ℝ) := by
          push_cast
          ring
        rw [h_cast] at h_rem_half
        linarith
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ := by
        rw [← h2x]
        exact smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le Nat.one_le_two_pow hu_pos hu_odd hu_smooth
      have h_buchstab_G_real :
          ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
            (∑ k ∈ K,
              (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
            (∑ p ∈ P_sdiff, (G (u * p) (p - 1) : ℝ)) ≤
            (G u y₀ : ℝ) := by
        exact_mod_cast h_buchstab_G
      have h_rec_real :
          (RHS u y₀ : ℝ) =
            ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 ^ (2 * m + 2))).card : ℝ) +
              (∑ k ∈ K,
                (((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℕ) : ℝ)) +
              (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) +
              (∑ p ∈ P_sdiff, (RHS (u * p) (p - 1) : ℝ)) := by
        exact_mod_cast h_rec_rhs
      have h_sum_frac :
          (1 / (18 * (d : ℝ) + 1)) * (x : ℝ) +
            ((18 * (d : ℝ)) / (18 * (d : ℝ) + 1)) * (x : ℝ) = (x : ℝ) := by
        have hd1_ne : (18 * (d : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hd1_ne]
        ring
      have h_goal_real :
          2 * (B : ℝ) * (u : ℝ) * (RHS u y₀ : ℝ) ≤
            2 * (B : ℝ) * (u : ℝ) * (G u y₀ : ℝ) + (x : ℝ) := by
        have h_mul_rec := congrArg (2 * (B : ℝ) * (u : ℝ) * ·) h_rec_real
        have h_mul_G :=
          mul_le_mul_of_nonneg_left h_buchstab_G_real (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) * (u : ℝ))
        linarith [h_mul_rec, h_mul_G, h_sum_children, h_rem_div, h_sum_frac]
      exact_mod_cast h_goal_real

/-- Pure-`ℕ` `4 ^ t`-free (in both conclusion and `h_quad`!) and Active-Child Decoupled (`b ≤ 2 ^ d * a₁`)
Euler-Product Buchstab Tree theorem for `roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_additive_tree_active_euler_free
    (t : ℕ) {m a₁ a₂ b d l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁)
    (hd_pos : 1 ≤ d) (hb_d : b ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      71663616 * ((18 * d + 1) ^ t * (m + 1)) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hB₀ : 1 ≤ 6 * (m + 1) := by omega
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  have h_inv := sum_sdiff_primesUpTo_two_pow_inv_le_mul_of_le_two_pow_mul hb_d
  have hP₁ := div_totient_prod_primesUpTo_two_pow_le hal₁
  have h_reach_pow : 2 ^ b ≤ 1 * 2 ^ (t * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) h_reach
  have h_quad' :
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 9 * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2 := by
    calc
      1327104 * ((18 * d + 1) ^ t * (6 * (m + 1))) * 9 * 3 ^ (36 * (l₁ + 1))
        = 71663616 * ((18 * d + 1) ^ t * (m + 1)) * 3 ^ (36 * (l₁ + 1)) := by ring
      _ ≤ (a₂ + 2) ^ 2 := h_quad
  have h_tree :=
    sum_roughMultiplierSieveSet_le_add_half_roughCofactorMultiplierSieveSum_active_euler_free
      t ha₁ le_rfl hy₁₂ hb_le hb_pow hP₁ hd_pos h_inv hB₀
      le_rfl (Nat.coprime_one_right 2) (by simp) (by simp) h_reach_pow h_quad' h_tail
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := 2 ^ (2 * m + 1)) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂)
      (z := 2 ^ (2 * m + 1 - b)) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h2x : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
    rw [← _root_.pow_succ']
  rw [h2x] at h_root
  have h_2base :
      2 * 2 ^ (2 * m + 1) ≤
        2 * (6 * (m + 1)) * 1 *
          ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
            (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
            (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
    calc
      2 * 2 ^ (2 * m + 1)
        ≤ 2 * (6 * (m + 1) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card) :=
          Nat.mul_le_mul_left 2 h_base
      _ = 2 * (6 * (m + 1)) * 1 *
            ∑ k ∈ (Finset.Icc 1 (2 ^ (2 * m + 1))).filter
              (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet (2 ^ (2 * m + 1)) 0 (2 ^ a₁) (k * 1)).card := by
          ring
  have h_comb := h_2base.trans (h_tree.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h_root) _))
  have h_norm : 2 * (6 * (m + 1)) * 1 = 12 * (m + 1) := by ring
  rw [h_norm] at h_comb
  omega

/-- Pure-`ℕ` `4 ^ t`-free (in both conclusion and `h_quad`!) and Active-Child Decoupled
Euler-Product Buchstab Tree theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_additive_tree_active_euler_free
    (t : ℕ) {m a₁ a₂ d l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hd_pos : 1 ≤ d) (hb_d : 2 * m + 1 - a₂ ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      71663616 * ((18 * d + 1) ^ t * (m + 1)) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_active_euler_free
      t hm ha₁ ha₁₂ hb_le hb_pow hd_pos hb_d hal₁ h_reach h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from `roughCofactorShiftedPrimes_card_ge_of_additive_tree_active_euler_free`! -/
theorem exists_totient_fiber_gt_of_additive_tree_active_euler_free
    (t : ℕ) {m a₁ a₂ b d l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (hb_pow : b ≤ 2 ^ a₁) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hd_pos : 1 ≤ d) (hb_d : b ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : b ≤ t * a₁)
    (h_quad :
      71663616 * ((18 * d + 1) ^ t * (m + 1)) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_additive_tree_active_euler_free
      t hm ha₁ ha₁₂ hb_le hb_pow hd_pos hb_d hal₁ h_reach h_quad h_tail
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

/-- Direct totient-fiber lower bound from `smoothShiftedPrimes_card_ge_of_additive_tree_active_euler_free`! -/
theorem exists_totient_fiber_gt_of_smooth_additive_tree_active_euler_free
    (t : ℕ) {m a₁ a₂ d l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁)
    (hd_pos : 1 ≤ d) (hb_d : 2 * m + 1 - a₂ ≤ 2 ^ d * a₁)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_reach : 2 * m + 1 - a₂ ≤ t * a₁)
    (h_quad :
      71663616 * ((18 * d + 1) ^ t * (m + 1)) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 8 * ((18 * d + 1) ^ t * (6 * (m + 1))) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_additive_tree_active_euler_free
      t hm ha₁ ha₁₂ hb_pow hd_pos hb_d hal₁ h_reach h_quad h_tail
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

/-- Set of `y₀`-rough, `y₂`-smooth multipliers `v ∈ [1, Z / u]` parametrizing all internal
Buchstab tree nodes `u * v ≤ Z` in the subtree rooted at `(u, y₀)`. -/
def roughBranchSet (Z y₀ y₂ u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Z / u)).filter
    (fun v => Disjoint v.primeFactors (primesUpTo y₀) ∧ v.primeFactors ⊆ primesUpTo y₂)

/-- Fundamental `minFac` Buchstab superadditivity for `roughBranchSet`:
for any `1 ≤ u ≤ Z` and any `f : ℕ → ℕ`, the root term `f u` (`v = 1`) plus the sum over
`p ∈ primesUpTo y₂ \ primesUpTo y₀` and `v' ∈ roughBranchSet Z (p - 1) y₂ (u * p)` of `f (u * p * v')`
is bounded above by `∑ v ∈ roughBranchSet Z y₀ y₂ u, f (u * v)`, because `(p, v') ↦ p * v'`
injects into `roughBranchSet Z y₀ y₂ u \ {1}` with left inverse `v ↦ (v.minFac, v / v.minFac)`. -/
theorem add_sum_roughBranchSet_le
    {Z y₀ y₂ u : ℕ} (hu_pos : 1 ≤ u) (huZ : u ≤ Z) (f : ℕ → ℕ) :
    f u +
      (∑ p ∈ primesUpTo y₂ \ primesUpTo y₀,
        ∑ v' ∈ roughBranchSet Z (p - 1) y₂ (u * p), f (u * p * v')) ≤
      ∑ v ∈ roughBranchSet Z y₀ y₂ u, f (u * v) := by
  let P_sdiff := primesUpTo y₂ \ primesUpTo y₀
  let img := fun p => (roughBranchSet Z (p - 1) y₂ (u * p)).image (fun v' => p * v')
  have h_minFac_of_mem :
      ∀ p ∈ P_sdiff, ∀ v ∈ img p, v.minFac = p ∧ 2 ≤ v ∧ v ∈ roughBranchSet Z y₀ y₂ u := by
    intro p hp v hv
    rcases Finset.mem_sdiff.mp hp with ⟨hp_up₂, hp_not_y₀⟩
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
    have hp_gt_y₀ : y₀ < p := by
      by_contra h_le
      apply hp_not_y₀
      unfold primesUpTo
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
    rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
    unfold roughBranchSet at hv'
    rcases Finset.mem_filter.mp hv' with ⟨hv'_icc, hv'_disj, hv'_smooth⟩
    rcases Finset.mem_Icc.mp hv'_icc with ⟨hv'_ge, hv'_le⟩
    have hpv'_ge2 : 2 ≤ p * v' := by
      have := hp_prime.two_le
      nlinarith
    have h_min : (p * v').minFac = p := by
      refine le_antisymm (Nat.minFac_le_of_dvd hp_prime.two_le (dvd_mul_right p v')) ?_
      have hm_prime : (p * v').minFac.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : (p * v').minFac ∣ p * v' := Nat.minFac_dvd (p * v')
      rcases hm_prime.dvd_mul.mp hm_dvd with h_dvd_p | h_dvd_v'
      · have h_eq := (Nat.dvd_prime hp_prime).mp h_dvd_p |>.resolve_left hm_prime.ne_one
        omega
      · have hm_pf : (p * v').minFac ∈ v'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hm_prime, h_dvd_v', by omega⟩
        have hm_not : (p * v').minFac ∉ primesUpTo (p - 1) :=
          Finset.disjoint_left.mp hv'_disj hm_pf
        by_contra hlt
        apply hm_not
        unfold primesUpTo
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm_prime.pos, by omega⟩, hm_prime⟩
    refine ⟨h_min, hpv'_ge2, ?_⟩
    unfold roughBranchSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpv'_le : p * v' ≤ Z / u := by
      rw [Nat.le_div_iff_mul_le hu_pos]
      have h_mul : v' * (u * p) ≤ Z :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hu_pos hp_prime.pos)).mp hv'_le
      calc
        p * v' * u = v' * (u * p) := by ring
        _ ≤ Z := h_mul
    have hy₀_p1 : y₀ ≤ p - 1 := by omega
    have h_pf : (p * v').primeFactors = {p} ∪ v'.primeFactors := by
      rw [Nat.primeFactors_mul hp_prime.ne_zero (by omega), hp_prime.primeFactors]
    refine ⟨⟨by omega, hpv'_le⟩, ?_, ?_⟩
    · rw [h_pf, Finset.disjoint_union_left, Finset.disjoint_singleton_left]
      exact ⟨hp_not_y₀, Disjoint.mono_right (primesUpTo_mono hy₀_p1) hv'_disj⟩
    · rw [h_pf, Finset.union_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hp_up₂, hv'_smooth⟩
  have h_disj : Set.PairwiseDisjoint (P_sdiff : Set ℕ) img := by
    intro p₁ hp₁ p₂ hp₂ hpne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ := (h_minFac_of_mem p₁ hp₁ v hv₁).1
    have h₂ := (h_minFac_of_mem p₂ hp₂ v hv₂).1
    exact hpne (h₁.symm.trans h₂)
  have h_sum_biUnion :
      (∑ v ∈ P_sdiff.biUnion img, f (u * v)) =
        ∑ p ∈ P_sdiff, ∑ v' ∈ roughBranchSet Z (p - 1) y₂ (u * p), f (u * p * v') := by
    rw [Finset.sum_biUnion h_disj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have h_inj : Set.InjOn (fun v' : ℕ => p * v') (roughBranchSet Z (p - 1) y₂ (u * p)) := by
      intro v₁ _ v₂ _ h_eq
      exact Nat.eq_of_mul_eq_mul_left hp_prime.pos h_eq
    rw [Finset.sum_image h_inj]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [mul_assoc]
  have h1_not_mem : 1 ∉ P_sdiff.biUnion img := by
    intro h1
    rcases Finset.mem_biUnion.mp h1 with ⟨p, hp, h1_img⟩
    have h_ge2 := (h_minFac_of_mem p hp 1 h1_img).2.1
    omega
  have h1_mem_branch : 1 ∈ roughBranchSet Z y₀ y₂ u := by
    unfold roughBranchSet
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, (Nat.le_div_iff_mul_le hu_pos).mpr (by omega)⟩, by simp, by simp⟩
  have h_cons_sub :
      Finset.cons 1 (P_sdiff.biUnion img) h1_not_mem ⊆ roughBranchSet Z y₀ y₂ u := by
    intro v hv
    rcases Finset.mem_cons.mp hv with rfl | hv_bi
    · exact h1_mem_branch
    · rcases Finset.mem_biUnion.mp hv_bi with ⟨p, hp, hv_img⟩
      exact (h_minFac_of_mem p hp v hv_img).2.2
  calc
    f u + ∑ p ∈ P_sdiff, ∑ v' ∈ roughBranchSet Z (p - 1) y₂ (u * p), f (u * p * v')
      = f (u * 1) + ∑ v ∈ P_sdiff.biUnion img, f (u * v) := by
          rw [mul_one, h_sum_biUnion]
    _ = ∑ v ∈ Finset.cons 1 (P_sdiff.biUnion img) h1_not_mem, f (u * v) := by
          rw [Finset.sum_cons]
    _ ≤ ∑ v ∈ roughBranchSet Z y₀ y₂ u, f (u * v) :=
          Finset.sum_le_sum_of_subset h_cons_sub

/-- Pure-`ℕ` Unweighted Buchstab Tree Telescoping Theorem:
without any tree weights `u`, `(18 * d + 1) ^ t`, `4 ^ t`, or real divisions, for any node
`(u, y₀)` with `2 ^ b ≤ u * 2 ^ (t * a₁)`, the Buchstab sum `RHS(u, y₀)` is bounded above by
`G(u, y₀)` plus the flat sum of `Rem_{> w}(u * v)` over `v ∈ roughBranchSet (2 ^ b) y₀ (2 ^ a₂) u`! -/
theorem sum_roughMultiplierSieveSet_le_roughCofactorMultiplierSieveSum_add_sum_roughBranchSet
    (t : ℕ) {x w a₁ a₂ b y₀ u : ℕ}
    (ha₁ : 1 ≤ a₁) (hy₀_ge : 2 ^ a₁ ≤ y₀) (hy₀_le : y₀ ≤ 2 ^ a₂)
    (hw_pos : 1 ≤ w) (hxz : x / 2 ^ b ≤ w)
    (hu_pos : 1 ≤ u) (hu_odd : Nat.Coprime 2 u)
    (hu_smooth : u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (h_reach : 2 ^ b ≤ u * 2 ^ (t * a₁)) :
    let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
    (∑ k ∈ K, (roughMultiplierSieveSet x 0 y₀ (k * u)).card) ≤
      roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u y₀ +
        ∑ v ∈ roughBranchSet (2 ^ b) y₀ (2 ^ a₂) u,
          ∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * (u * v))).card := by
  intro K
  have hy₁ : 2 ≤ 2 ^ a₁ := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha₁
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := hy₀_ge.trans hy₀_le
  induction t generalizing y₀ u with
  | zero =>
    rw [zero_mul, pow_zero, mul_one] at h_reach
    have h_eq :=
      roughCofactorMultiplierSieveSum_eq_of_le (y₀ := y₀)
        hy₁ hy₁₂ Nat.one_le_two_pow h_reach hxz hu_smooth
    rw [h_eq]
    exact Nat.le_add_right _ _
  | succ t ih =>
    by_cases h_ge : 2 ^ b ≤ u
    · have h_eq :=
        roughCofactorMultiplierSieveSum_eq_of_le (y₀ := y₀)
          hy₁ hy₁₂ Nat.one_le_two_pow h_ge hxz hu_smooth
      rw [h_eq]
      exact Nat.le_add_right _ _
    · have hu_le_b : u ≤ 2 ^ b := Nat.le_of_not_ge h_ge
      let f : ℕ → ℕ := fun u' => ∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u')).card
      let RHS := fun u' y' => ∑ k ∈ K, (roughMultiplierSieveSet x 0 y' (k * u')).card
      let G := fun u' y' => roughCofactorMultiplierSieveSum x (2 ^ a₁) (2 ^ a₂) w u' y'
      let P_sdiff := primesUpTo (2 ^ a₂) \ primesUpTo y₀
      have h_split_w :
          (∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            f u := by
        dsimp [f]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (Finset.card_sdiff_add_card_eq_card
          (roughMultiplierSieveSet_subset_of_le_w hw_pos)).symm
      have h_rec :=
        sum_roughMultiplierSieveSet_zero_eq_smoothCofactorShiftedPrimes_add_one_add_sum
          (x := x) hy₁ hy₀_le hu_pos hu_odd
      rw [Finset.sum_comm] at h_rec
      have h_rec_rhs :
          RHS u y₀ =
            (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 * x)).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              f u +
              ∑ p ∈ P_sdiff, RHS (u * p) (p - 1) := by
        dsimp [RHS, K, P_sdiff]
        rw [h_rec]
        have h_s :
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card) =
            (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁)),
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            f u := h_split_w
        rw [h_s, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      have h_children :
          ∀ p ∈ P_sdiff,
            RHS (u * p) (p - 1) ≤
              G (u * p) (p - 1) +
                ∑ v' ∈ roughBranchSet (2 ^ b) (p - 1) (2 ^ a₂) (u * p), f (u * p * v') := by
        intro p hp_mem
        rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_up₂, hp_not_y₀⟩
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_up₂).2
        have hp_gt_y₀ : y₀ < p := by
          by_contra h_le
          apply hp_not_y₀
          unfold primesUpTo
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hp_prime.pos, Nat.le_of_not_lt h_le⟩, hp_prime⟩
        have hp_ge_a₁ : 2 ^ a₁ ≤ p := hy₀_ge.trans hp_gt_y₀.le
        have hp_gt_2 : 2 < p := lt_of_le_of_lt (hy₁.trans hy₀_ge) hp_gt_y₀
        have hp_odd : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => by
            have : p = 2 := (Nat.Prime.dvd_iff_eq hp_prime (by decide)).mp h2
            omega
        have hup_pos : 1 ≤ u * p := Nat.mul_pos hu_pos hp_prime.pos
        have hup_odd : Nat.Coprime 2 (u * p) := hu_odd.mul_right hp_odd
        have hup_smooth : (u * p).primeFactors ⊆ primesUpTo (2 ^ a₂) := by
          rw [Nat.primeFactors_mul (by omega) hp_prime.ne_zero, hp_prime.primeFactors,
            Finset.union_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hu_smooth, hp_up₂⟩
        have hp1_ge : 2 ^ a₁ ≤ p - 1 := by omega
        have hp1_le : p - 1 ≤ 2 ^ a₂ := by
          have hp_le_a₂ : p ≤ 2 ^ a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_up₂).1).2
          omega
        have h_reach_up : 2 ^ b ≤ (u * p) * 2 ^ (t * a₁) := by
          calc
            2 ^ b ≤ u * 2 ^ ((t + 1) * a₁) := h_reach
            _ = u * (2 ^ a₁ * 2 ^ (t * a₁)) := by
                rw [Nat.add_mul, one_mul, pow_add, mul_comm (2 ^ (t * a₁))]
            _ = (u * 2 ^ a₁) * 2 ^ (t * a₁) := by ring
            _ ≤ (u * p) * 2 ^ (t * a₁) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left u hp_ge_a₁)
        exact ih hp1_ge hp1_le hup_pos hup_odd hup_smooth h_reach_up
      have h_sum_children :
          (∑ p ∈ P_sdiff, RHS (u * p) (p - 1)) ≤
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) +
              ∑ p ∈ P_sdiff,
                ∑ v' ∈ roughBranchSet (2 ^ b) (p - 1) (2 ^ a₂) (u * p), f (u * p * v') := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum h_children
      have h_buchstab_G :
          (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 * x)).card +
            (∑ k ∈ K,
              (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
            (∑ p ∈ P_sdiff, G (u * p) (p - 1)) ≤
            G u y₀ :=
        smoothCofactorShiftedPrimes_add_sdiff_add_sum_le_roughCofactorMultiplierSieveSum
          hy₁ hy₁₂ hy₀_le hw_pos hu_pos hu_odd hu_smooth
      have h_branch := add_sum_roughBranchSet_le (y₀ := y₀) (y₂ := 2 ^ a₂) hu_pos hu_le_b f
      calc
        RHS u y₀
          ≤ (smoothCofactorShiftedPrimes (2 ^ a₁) u (2 * x)).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              f u +
              ((∑ p ∈ P_sdiff, G (u * p) (p - 1)) +
                ∑ p ∈ P_sdiff,
                  ∑ v' ∈ roughBranchSet (2 ^ b) (p - 1) (2 ^ a₂) (u * p), f (u * p * v')) := by
            rw [h_rec_rhs]
            exact Nat.add_le_add_left h_sum_children _
        _ = ((smoothCofactorShiftedPrimes (2 ^ a₁) u (2 * x)).card +
              (∑ k ∈ K,
                (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u) \
                  roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) +
              (∑ p ∈ P_sdiff, G (u * p) (p - 1))) +
            (f u +
              ∑ p ∈ P_sdiff,
                ∑ v' ∈ roughBranchSet (2 ^ b) (p - 1) (2 ^ a₂) (u * p), f (u * p * v')) := by
            ring
        _ ≤ G u y₀ + ∑ v ∈ roughBranchSet (2 ^ b) y₀ (2 ^ a₂) u, f (u * v) :=
            Nat.add_le_add h_buchstab_G h_branch

/-- Root (`u = 1, y₀ = 2 ^ a₁`) Pure-`ℕ` Unweighted Buchstab Tree Telescoping Theorem:
for any `1 ≤ a₁ ≤ a₂`, `1 ≤ w`, and `x / 2 ^ b ≤ w`, the root sum
`∑ k ∈ K, (roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card` is bounded above by
`(roughCofactorShiftedPrimes (2 ^ a₂) w (2 * x)).card` plus the flat sum over
`u ∈ U'(2 ^ b)` of `∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card` —
completely free of `t`, `d`, `(18 * d + 1) ^ t`, `4 ^ t`, and `b ≤ 2 ^ a₁`! -/
theorem sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
    {x w a₁ a₂ b : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hw_pos : 1 ≤ w) (hxz : x / 2 ^ b ≤ w) :
    let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
    let U' := (Finset.Icc 1 (2 ^ b)).filter
      (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
    (∑ k ∈ K, (roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card) ≤
      (roughCofactorShiftedPrimes (2 ^ a₂) w (2 * x)).card +
        ∑ u ∈ U', ∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card := by
  intro K U'
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have h_reach : 2 ^ b ≤ 1 * 2 ^ (b * a₁) := by
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right b ha₁)
  have h_tree :=
    sum_roughMultiplierSieveSet_le_roughCofactorMultiplierSieveSum_add_sum_roughBranchSet
      b ha₁ le_rfl hy₁₂ hw_pos hxz le_rfl (Nat.coprime_one_right 2) (by simp) h_reach
  have h_root :=
    roughCofactorMultiplierSieveSum_le_card_roughCofactorShiftedPrimes
      (x := x) (y₁ := 2 ^ a₁) (y₂ := 2 ^ a₂) (z := w) (u := 1) (y₀ := 2 ^ a₁) le_rfl le_rfl
  have h_branch_one : roughBranchSet (2 ^ b) (2 ^ a₁) (2 ^ a₂) 1 = U' := by
    unfold roughBranchSet
    rw [Nat.div_one]
  dsimp at h_tree
  rw [h_branch_one] at h_tree
  have h_sum_eq :
      (∑ v ∈ U', ∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * (1 * v))).card) =
        ∑ u ∈ U', ∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun k _ => by rw [one_mul]
  rw [h_sum_eq] at h_tree
  exact h_tree.trans (Nat.add_le_add_right h_root _)

/-- `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free, Sub-Critical Window-Free
`u`-Summed Bilinear Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
combines the pure-`ℕ` Unweighted Buchstab Tree Telescoping Theorem
(`sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U`) with
`sum_roughMultiplierSieveSet_w_mul_le_u_summed_bilinear_harmonic_cancel_selberg`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel
    {m a₁ a₂ b U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hbl : 2 ^ b ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 12582912 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let U' := (Finset.Icc 1 L).filter
    (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧ u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans hbl
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hUb_sub : U_b ⊆ U' := by
    intro u hu
    dsimp [U_b, U'] at hu ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    exact ⟨⟨hu.1.1, hu.1.2.trans hbl⟩, hu.2⟩
  have hKL_le_M : min (x / w) (x / 2 ^ a₂) * L ≤ M := by
    have h_xw : x / w = 2 ^ b := by
      dsimp [x, w]
      rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
      congr 1
      omega
    have h_min : min (x / w) (x / 2 ^ a₂) ≤ 2 ^ b := by
      rw [← h_xw]
      exact min_le_left _ _
    exact (Nat.mul_le_mul_right L h_min).trans hbLM
  dsimp at hU_sum
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hU_sum_pos_nat : 1 ≤ U_sum := by
    by_contra h0
    have h_eq0 : U_sum = 0 := by omega
    subst h_eq0
    omega
  have hU_sum_pos : (0 : ℝ) < (U_sum : ℝ) := by exact_mod_cast hU_sum_pos_nat
  have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) + 2 := by positivity
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hw_real_pos : (0 : ℝ) < (w : ℝ) := by dsimp [w]; positivity
  have h_denom_le :
      ((a₁ : ℝ) + 2) * (U_sum : ℝ) ≤
        ((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
    mul_le_mul_of_nonneg_left hU_sum ha₁_pos.le
  have h_main :
      524288 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_step1 :
        524288 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) ≤
          524288 * (x : ℝ) / (((a₁ : ℝ) + 2) * (U_sum : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_denom_le
    refine h_step1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_quad_real : 12582912 * ((m : ℝ) + 1) ≤ ((a₁ : ℝ) + 2) * (U_sum : ℝ) := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_Ub_inv_le : (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) ≤ (b : ℝ) + 1 := by
    have h_sub_icc : U_b ⊆ Finset.Icc 1 (2 ^ b) := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_icc (fun _ _ _ => by positivity)).trans
      (sum_Icc_two_pow_inv_le b)
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) +
          2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_min_u : min (x / (u * w)) (x / (u * 2 ^ a₂)) * L ≤ M := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu1) (by omega)
      have h_uy : x / (u * 2 ^ a₂) ≤ x / 2 ^ a₂ :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left (2 ^ a₂) hu1) Nat.one_le_two_pow
      exact (Nat.mul_le_mul_right L (min_le_min h_uw h_uy)).trans hKL_le_M
    exact sum_roughMultiplierSieveSet_w_mul_le_bilinear_harmonic_cancel_selberg
      hu1 hw_pos hL hy₁₂ hu_rough le_rfl ha₁LM hMz h_min_u
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        524288 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * ((b : ℝ) + 1) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_U'_eq :
          U' = (Finset.Icc 1 L).filter
            (fun u' => u'.primeFactors ⊆ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) := by
        ext u'
        dsimp [U']
        rw [Finset.mem_filter, Finset.mem_filter, Finset.subset_sdiff]
        tauto
      have h_sum_u :
          (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤
            256 * ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
        have h_raw := sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv
          (primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) L
        rw [← h_U'_eq] at h_raw
        exact h_raw
      have h_factor :
          (∑ u ∈ U_b,
            2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
              (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) =
          (2048 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (2048 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (2048 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
              (256 * ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 524288 * (x : ℝ) / (((a₁ : ℝ) + 2) * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by
            field_simp [ha₁_pos.ne', hU'_pos.ne']
            ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * ((b : ℝ) + 1) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_tail_real : 48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by
      dsimp [w]
      exact_mod_cast h_tail
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * ((b : ℝ) + 1) =
          (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ hw_real_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free, Sub-Critical Window-Free
`u`-Summed Bilinear Harmonic-Cancellation Theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel
    {m a₁ a₂ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hbl : 2 ^ (2 * m + 1 - a₂) ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M)
    (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 12582912 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail :
      48 * (m + 1) * (2 * m + 1 - a₂ + 1) * z ^ 4 ≤
        2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel
      hm ha₁ ha₁₂ hb_le hbl ha₁LM hbLM hMz hU_sum h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Pure-`ℕ` `u`-Summed Bilinear Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`
with `U_sum` discharged via `le_sum_smooth_rough_inv_of_le_and_two_pow_le`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat
    {m a₁ a₂ b l₁ ℓ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hbl : 2 ^ b ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_quad : 12582912 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_le_and_two_pow_le ha₁_l hℓ_a₂ hℓL)
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel
    hm ha₁ ha₁₂ hb_le hbl ha₁LM hbLM hMz hU_real h_quad h_tail

/-- Pure-`ℕ` `u`-Summed Bilinear Harmonic-Cancellation Theorem for `smoothShiftedPrimes`
with `U_sum` discharged via `le_sum_smooth_rough_inv_of_le_and_two_pow_le`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat
    {m a₁ a₂ l₁ ℓ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hbl : 2 ^ (2 * m + 1 - a₂) ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_quad : 12582912 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail :
      48 * (m + 1) * (2 * m + 1 - a₂ + 1) * z ^ 4 ≤
        2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat
      hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_le hbl hℓL ha₁LM hbLM hMz hU_sum h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat`! -/
theorem exists_totient_fiber_gt_of_u_summed_bilinear_harmonic_cancel_nat
    {m a₁ a₂ b l₁ ℓ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hbl : 2 ^ b ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ b * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_quad : 12582912 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat
      hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_le hbl hℓL ha₁LM hbLM hMz hU_sum h_quad h_tail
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
`smoothShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_bilinear_harmonic_cancel_nat
    {m a₁ a₂ l₁ ℓ U_sum L M z m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hbl : 2 ^ (2 * m + 1 - a₂) ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 ^ a₁ * L ≤ M) (hbLM : 2 ^ (2 * m + 1 - a₂) * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_quad : 12582912 * (m + 1) ≤ (a₁ + 2) * U_sum)
    (h_tail :
      48 * (m + 1) * (2 * m + 1 - a₂ + 1) * z ^ 4 ≤
        2 ^ (2 * m + 1 - (2 * m + 1 - a₂)))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_bilinear_harmonic_cancel_nat
      hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hbl hℓL ha₁LM hbLM hMz hU_sum h_quad h_tail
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

/-- Auxiliary `M₁`-parameterized `u`-Summed Euler-Product Theorem for `roughCofactorShiftedPrimes`. -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_aux
    {m a₁ a₂ b M₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (h_quad : 2038431744 * (m + 1) * (b + 1) * M₁ ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
  let j := a₂ / 9
  let z := 2 ^ (2 * j)
  dsimp at hP₁_le
  have hja₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.div_le_self a₂ 9)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hj2_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
  have ha₂_pos : (0 : ℝ) < ((2 ^ a₂ : ℕ) : ℝ) := by positivity
  have hj_nat : a₂ + 2 ≤ 9 * (j + 2) := by dsimp [j]; omega
  have hj_sq_nat : (a₂ + 2) ^ 2 ≤ 81 * (j + 2) ^ 2 := by
    calc
      (a₂ + 2) ^ 2 ≤ (9 * (j + 2)) ^ 2 := Nat.pow_le_pow_left hj_nat 2
      _ = 81 * (j + 2) ^ 2 := by ring
  have hj_sq_real : ((a₂ : ℝ) + 2) ^ 2 ≤ 81 * ((j : ℝ) + 2) ^ 2 := by
    exact_mod_cast hj_sq_nat
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (b : ℝ) + 1 := by
    have h_sub_icc : U_b ⊆ Finset.Icc 1 (2 ^ b) := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_icc (fun _ _ _ => by positivity)).trans
      (sum_Icc_two_pow_inv_le b)
  have h_Ub_eq :
      U_b = (Finset.Icc 1 (2 ^ b)).filter
        (fun u => u.primeFactors ⊆ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) := by
    ext u
    dsimp [U_b]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.subset_sdiff]
    tauto
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤ 256 * ((b : ℝ) + 1) := by
    have h_raw := sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv
      (primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) (2 ^ b)
    rw [← h_Ub_eq] at h_raw
    exact h_raw.trans (mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity))
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
            (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
          2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_mono_nat :
        (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) ≤
          ∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.card_le_card (roughMultiplierSieveSet_subset_of_le_w hw_pos)
    have h_mono_real :
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          ∑ k ∈ K, ((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card : ℝ) := by
      exact_mod_cast h_mono_nat
    exact h_mono_real.trans
      (sum_roughMultiplierSieveSet_one_mul_le_euler_selberg
        (x := x) hu1 Nat.one_le_two_pow hu_rough hja₂ (le_rfl : 2 ^ (2 * j) ≤ z))
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((b : ℝ) + 1) * (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * ((b : ℝ) + 1) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b,
            4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
              (x : ℝ) / ((j : ℝ) + 2) ^ 2) =
          (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
              (256 * ((b : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((b : ℝ) + 1) * (x : ℝ) /
              ((j : ℝ) + 2) ^ 2 := by ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) *
              (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((b : ℝ) + 1) * (x : ℝ) / ((j : ℝ) + 2) ^ 2 ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj2_pos (by positivity)]
    have h_quad_real :
        2038431744 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * (M₁ : ℝ) ≤
          ((a₂ : ℝ) + 2) ^ 2 := by
      exact_mod_cast h_quad
    have h_quad_P₁ :
        2038431744 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤
          81 * ((j : ℝ) + 2) ^ 2 := by
      calc
        2038431744 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * ((P₁ : ℝ) / (P₁.totient : ℝ))
          ≤ 2038431744 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * (M₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hP₁_le (by positivity)
        _ ≤ ((a₂ : ℝ) + 2) ^ 2 := h_quad_real
        _ ≤ 81 * ((j : ℝ) + 2) ^ 2 := hj_sq_real
    have h_mul := mul_le_mul_of_nonneg_right h_quad_P₁ hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * ((b : ℝ) + 1) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ a₂ := by
      calc
        48 * (m + 1) * (b + 1) * z ^ 4
          ≤ 2 ^ (a₂ / 9) * (2 ^ (2 * (a₂ / 9))) ^ 4 :=
            Nat.mul_le_mul_right _ h_tail
        _ = 2 ^ (9 * (a₂ / 9)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a₂ 9)
    have h_pow_real :
        48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * (z : ℝ) ^ 4 ≤ ((2 ^ a₂ : ℕ) : ℝ) := by
      exact_mod_cast h_pow_nat
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * ((b : ℝ) + 1) =
          (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 * (x : ℝ)) / ((2 ^ a₂ : ℕ) : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_pow_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- Complete `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free,
Sub-Critical Window-Free, `L`-Free, `M`-Free, `z`-Free, `U_sum`-Free Euler-Product Theorem
for `roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free
    {m a₁ a₂ b l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_quad : 2038431744 * (m + 1) * (b + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card :=
  roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_aux
    hm ha₁ ha₁₂ hb_le (div_totient_prod_primesUpTo_two_pow_le hal₁) h_quad h_tail

/-- Complete `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free,
Sub-Critical Window-Free, `L`-Free, `M`-Free, `z`-Free, `U_sum`-Free Euler-Product Theorem
for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_euler_free
    {m a₁ a₂ l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_quad :
      2038431744 * (m + 1) * (2 * m + 1 - a₂ + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free
      hm ha₁ ha₁₂ hb_le hal₁ h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free`! -/
theorem exists_totient_fiber_gt_of_u_summed_euler_free
    {m a₁ a₂ b l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_quad : 2038431744 * (m + 1) * (b + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free
      hm ha₁ ha₁₂ hb_le hal₁ h_quad h_tail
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
`smoothShiftedPrimes_card_ge_of_u_summed_euler_free`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_euler_free
    {m a₁ a₂ l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_quad :
      2038431744 * (m + 1) * (2 * m + 1 - a₂ + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_euler_free
      hm ha₁ ha₁₂ hal₁ h_quad h_tail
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

/-- At `a₁ = 1`, `P₁ = ∏ q ∈ primesUpTo (2 ^ 1), q = 2` and `P₁.totient = 1`, so
`(P₁ : ℝ) / (P₁.totient : ℝ) ≤ 2` (eliminating `3 ^ 72` completely!). -/
lemma div_totient_prod_primesUpTo_two_le_two :
    let P₁ := ∏ q ∈ primesUpTo (2 ^ 1), q
    ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
  intro P₁
  have hP₁ : P₁ = 2 := by decide
  have hP₁_tot : (2 : ℕ).totient = 1 := by decide
  rw [hP₁, hP₁_tot]
  norm_num

/-- At `a₁ = 1`, `∑ u' ∈ U'(L), 1 / u' ≥ (ℓ + 2) / 4` (with `M₁ = 2` instead of `3 ^ 72`!). -/
theorem le_sum_smooth_rough_inv_one_of_le_and_two_pow_le
    {a₂ ℓ L : ℕ} (hℓ_a₂ : ℓ ≤ a₂) (hℓL : 2 ^ ℓ ≤ L) :
    let U' := (Finset.Icc 1 L).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ 1)) ∧
        u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
    ((ℓ + 2 : ℝ) / (2 * ((2 : ℕ) : ℝ))) ≤
      ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
  have hS₁_le :
      (∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ ℓ)).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1)),
        (1 : ℝ) / (k : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
    let P₁ := ∏ p ∈ primesUpTo (2 ^ 1), p
    have hP₁_pos : 0 < P₁ :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    have hP₁_pf : P₁.primeFactors = primesUpTo (2 ^ 1) :=
      Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2
    have h_euler :=
      sum_Icc_filter_primeFactors_subset_inv_le_div_totient
        (2 ^ ℓ) (primesUpTo (2 ^ 1)) hP₁_pos (le_of_eq hP₁_pf.symm)
    exact h_euler.trans div_totient_prod_primesUpTo_two_le_two
  exact le_sum_smooth_rough_inv_of_le_and_sum_le (by decide) hℓ_a₂ hℓL hS₁_le

/-- `a₁`-Free, `l₁`-Free, `3 ^ (36 * (l₁ + 1))`-Free, `t`-Free, `d`-Free, `4 ^ t`-Free,
`(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free, Sub-Critical Window-Free, `L`-Free, `M`-Free,
`z`-Free, `U_sum`-Free Euler-Product Theorem for `roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_one
    {m a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (h_quad : 4076863488 * (m + 1) * (b + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have h_quad' : 2038431744 * (m + 1) * (b + 1) * 2 ≤ (a₂ + 2) ^ 2 := by linarith
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_aux
    (a₁ := 1) (M₁ := 2) hm le_rfl ha₂ hb_le div_totient_prod_primesUpTo_two_le_two h_quad' h_tail

/-- `a₁`-Free, `l₁`-Free, `3 ^ (36 * (l₁ + 1))`-Free, `t`-Free, `d`-Free, `4 ^ t`-Free,
`(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free, Sub-Critical Window-Free, `L`-Free, `M`-Free,
`z`-Free, `U_sum`-Free Euler-Product Theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_euler_free_one
    {m a₂ : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (h_quad : 4076863488 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_one
      hm ha₂ hb_le h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- `hbLM`-Free, `t`-Free, `d`-Free, `4 ^ t`-Free, `(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free,
Sub-Critical Window-Free `u`-Summed Bilinear Harmonic-Cancellation Theorem for
`roughCofactorShiftedPrimes`:
combines `sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U` with
`sum_roughMultiplierSieveSet_w_mul_le_hbLM_free_bilinear_selberg` and
`sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv`, eliminating `hbLM : 2 ^ b * L ≤ M`
while cancelling one factor of `∑ u' ∈ U', 1 / u'`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_aux
    {m a₁ a₂ b M₁ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hbl : 2 ^ b ≤ L) (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (hU_sum :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))
    (h_quad : 25165824 * (m + 1) * M₁ ≤ (a₁ + 2) ^ 2 * U_sum)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let U' := (Finset.Icc 1 L).filter
    (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧ u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
  dsimp at hP₁_le hU_sum
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hL : 1 ≤ L := Nat.one_le_two_pow.trans hbl
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hUb_sub : U_b ⊆ U' := by
    intro u hu
    dsimp [U_b, U'] at hu ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    exact ⟨⟨hu.1.1, hu.1.2.trans hbl⟩, hu.2⟩
  have h1_mem_U' : 1 ∈ U' := by
    dsimp [U']
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hL⟩, by simp, by simp⟩
  have hU'_pos : 0 < ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_U'
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have ha₁_pos : (0 : ℝ) < ((a₁ : ℝ) + 2) ^ 2 := by positivity
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hw_real_pos : (0 : ℝ) < (w : ℝ) := by dsimp [w]; positivity
  have h_Ub_inv_le : (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) ≤ (b : ℝ) + 1 := by
    have h_sub_icc : U_b ⊆ Finset.Icc 1 (2 ^ b) := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_icc (fun _ _ _ => by positivity)).trans
      (sum_Icc_two_pow_inv_le b)
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
            (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2) +
          2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    exact sum_roughMultiplierSieveSet_w_mul_le_hbLM_free_bilinear_selberg
      hu1 hw_pos hL hy₁₂ hu_rough le_rfl ha₁LM hMz
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) /
            (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * ((b : ℝ) + 1) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_U'_eq :
          U' = (Finset.Icc 1 L).filter
            (fun u' => u'.primeFactors ⊆ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) := by
        ext u'
        dsimp [U']
        rw [Finset.mem_filter, Finset.mem_filter, Finset.subset_sdiff]
        tauto
      have h_sum_u :
          (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤
            256 * ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
        have h_raw := sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv
          (primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) L
        rw [← h_U'_eq] at h_raw
        exact h_raw
      have h_factor :
          (∑ u ∈ U_b,
            4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
              (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) =
          (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) /
              (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) /
            (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) /
              (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) ^ 2)) *
              (256 * ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) /
              (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) := by
            field_simp [ha₁_pos.ne', hU'_pos.ne']
            ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) /
          (((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ))) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_quad_real :
        25165824 * ((m : ℝ) + 1) * (M₁ : ℝ) ≤ ((a₁ : ℝ) + 2) ^ 2 * (U_sum : ℝ) := by
      exact_mod_cast h_quad
    have h_quad_P₁ :
        25165824 * ((m : ℝ) + 1) * ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤
          ((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) := by
      calc
        25165824 * ((m : ℝ) + 1) * ((P₁ : ℝ) / (P₁.totient : ℝ))
          ≤ 25165824 * ((m : ℝ) + 1) * (M₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hP₁_le (by positivity)
        _ ≤ ((a₁ : ℝ) + 2) ^ 2 * (U_sum : ℝ) := h_quad_real
        _ ≤ ((a₁ : ℝ) + 2) ^ 2 * (∑ u' ∈ U', (1 : ℝ) / (u' : ℝ)) :=
            mul_le_mul_of_nonneg_left hU_sum ha₁_pos.le
    have h_mul := mul_le_mul_of_nonneg_right h_quad_P₁ hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * ((b : ℝ) + 1) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_tail_real : 48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by
      dsimp [w]
      exact_mod_cast h_tail
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * ((b : ℝ) + 1) =
          (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ hw_real_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- Pure-`ℕ` `hbLM`-Free `u`-Summed Bilinear Harmonic-Cancellation Theorem for
`roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_nat
    {m a₁ a₂ b l₁ ℓ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hbl : 2 ^ b ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_quad : 25165824 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₁ + 2) ^ 2 * U_sum)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ a₁)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    exact (cast_le_div_two_mul_of_mul_le (Nat.pow_pos (by decide)) hU_sum).trans
      (le_sum_smooth_rough_inv_of_le_and_two_pow_le ha₁_l hℓ_a₂ hℓL)
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_aux
    hm ha₁ ha₁₂ hb_le hbl ha₁LM hMz (div_totient_prod_primesUpTo_two_pow_le ha₁_l)
    hU_real h_quad h_tail

/-- Pure-`ℕ` `hbLM`-Free `u`-Summed Bilinear Harmonic-Cancellation Theorem for
`smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_nat
    {m a₁ a₂ l₁ ℓ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₁_l : a₁ + 1 ≤ 2 ^ l₁) (hℓ_a₂ : ℓ ≤ a₂)
    (hbl : 2 ^ (2 * m + 1 - a₂) ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 ^ a₁ * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 2 * 3 ^ (36 * (l₁ + 1)) * U_sum ≤ ℓ + 2)
    (h_quad : 25165824 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₁ + 2) ^ 2 * U_sum)
    (h_tail :
      48 * (m + 1) * (2 * m + 1 - a₂ + 1) * z ^ 4 ≤
        2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_nat
      hm ha₁ ha₁₂ ha₁_l hℓ_a₂ hb_le hbl hℓL ha₁LM hMz hU_sum h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- `a₁`-Free, `l₁`-Free, `3 ^ 72`-Free, `hbLM`-Free `u`-Summed Bilinear Harmonic-Cancellation
Theorem for `roughCofactorShiftedPrimes` (at `a₁ = 1`, where `M₁ = 2`)! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_nat
    {m a₂ b ℓ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hℓ_a₂ : ℓ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hbl : 2 ^ b ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 4 * U_sum ≤ ℓ + 2)
    (h_quad : 50331648 * (m + 1) ≤ 9 * U_sum)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have hU_real :
      let U' := (Finset.Icc 1 L).filter
        (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ 1)) ∧
          u'.primeFactors ⊆ primesUpTo (2 ^ a₂))
      (U_sum : ℝ) ≤ ∑ u' ∈ U', (1 : ℝ) / (u' : ℝ) := by
    intro U'
    have hU_sum' : 2 * 2 * U_sum ≤ ℓ + 2 := by linarith
    exact (cast_le_div_two_mul_of_mul_le (by decide) hU_sum').trans
      (le_sum_smooth_rough_inv_one_of_le_and_two_pow_le hℓ_a₂ hℓL)
  have h_quad' : 25165824 * (m + 1) * 2 ≤ (1 + 2) ^ 2 * U_sum := by linarith
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_aux
    (a₁ := 1) (M₁ := 2) hm le_rfl ha₂ hb_le hbl ha₁LM hMz
    div_totient_prod_primesUpTo_two_le_two hU_real h_quad' h_tail

/-- `a₁`-Free, `l₁`-Free, `3 ^ 72`-Free, `hbLM`-Free `u`-Summed Bilinear Harmonic-Cancellation
Theorem for `smoothShiftedPrimes` (at `a₁ = 1`, where `M₁ = 2`)! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_nat
    {m a₂ ℓ U_sum L M z : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hℓ_a₂ : ℓ ≤ a₂)
    (hbl : 2 ^ (2 * m + 1 - a₂) ≤ L) (hℓL : 2 ^ ℓ ≤ L)
    (ha₁LM : 2 * L ≤ M) (hMz : M * M ≤ z)
    (hU_sum : 4 * U_sum ≤ ℓ + 2)
    (h_quad : 50331648 * (m + 1) ≤ 9 * U_sum)
    (h_tail :
      48 * (m + 1) * (2 * m + 1 - a₂ + 1) * z ^ 4 ≤
        2 ^ (2 * m + 1 - (2 * m + 1 - a₂))) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_nat
      hm ha₂ hℓ_a₂ hb_le hbl hℓL ha₁LM hMz hU_sum h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Closed-Form (`L, M, z, U_sum, ℓ, a₁, l₁, t, d`-Free!) Bilinear Harmonic-Cancellation Theorem
for `roughCofactorShiftedPrimes`:
instantiates `roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_nat` at
`L = 2 ^ b`, `ℓ = min b a₂`, `M = 2 ^ (b + 1)`, `z = 2 ^ (2 * b + 2)`, and
`U_sum = (min b a₂ + 2) / 4`, yielding a linear-in-`m` and linear-in-`min b a₂` condition
`201326592 * (m + 1) ≤ 9 * min b a₂` with zero auxiliary parameters! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_closed
    {m a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hb_le : 9 * b + 8 ≤ 2 * m + 1)
    (h_quad : 201326592 * (m + 1) ≤ 9 * min b a₂)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - 9 * b - 8)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let L := 2 ^ b
  let ℓ := min b a₂
  let M := 2 ^ (b + 1)
  let z := 2 ^ (2 * b + 2)
  let U_sum := (ℓ + 2) / 4
  have hb_le' : b ≤ 2 * m + 1 := by omega
  have hℓ_a₂ : ℓ ≤ a₂ := min_le_right b a₂
  have hℓL : 2 ^ ℓ ≤ L := Nat.pow_le_pow_right (by decide) (min_le_left b a₂)
  have ha₁LM : 2 * L ≤ M := le_of_eq (_root_.pow_succ' 2 b).symm
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hU_sum : 4 * U_sum ≤ ℓ + 2 := Nat.mul_div_le (ℓ + 2) 4
  have h_quad' : 50331648 * (m + 1) ≤ 9 * U_sum := by
    dsimp [U_sum, ℓ]
    omega
  have h_tail' : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    calc
      48 * (m + 1) * (b + 1) * z ^ 4
        ≤ 2 ^ (2 * m + 1 - 9 * b - 8) * (2 ^ (2 * b + 2)) ^ 4 :=
          Nat.mul_le_mul_right _ h_tail
      _ = 2 ^ (2 * m + 1 - b) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_nat
    hm ha₂ hℓ_a₂ hb_le' le_rfl hℓL ha₁LM hMz hU_sum h_quad' h_tail'

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_hbLM_free_bilinear_one_closed
    {m a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hb_le : 9 * b + 8 ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_quad : 201326592 * (m + 1) ≤ 9 * min b a₂)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - 9 * b - 8))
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
    roughCofactorShiftedPrimes_card_ge_of_u_summed_hbLM_free_bilinear_one_closed
      hm ha₂ hb_le h_quad h_tail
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
`roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_one`
(zero auxiliary sieve parameters: only `m, a₂, b, m₀`!) -/
theorem exists_totient_fiber_gt_of_u_summed_euler_free_one
    {m a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_quad : 4076863488 * (m + 1) * (b + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9))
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
    roughCofactorShiftedPrimes_card_ge_of_u_summed_euler_free_one
      hm ha₂ hb_le h_quad h_tail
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
`smoothShiftedPrimes_card_ge_of_u_summed_euler_free_one`
(zero auxiliary sieve parameters: only `m, a₂, m₀`!) -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_euler_free_one
    {m a₂ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (h_quad : 4076863488 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_euler_free_one
      hm ha₂ h_quad h_tail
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

/-- Complete `(b + 1)`-Free, `a₁`-Free, `l₁`-Free, `t`-Free, `d`-Free, `4 ^ t`-Free,
`(18 * d + 1) ^ t`-Free, `b ≤ 2 ^ a₁`-Free, Sub-Critical Window-Free, `L`-Free, `M`-Free,
`z`-Free, `U_sum`-Free Euler-Product Theorem for `roughCofactorShiftedPrimes`:
bounds `∑ u ∈ U_b, u / φ(u)^2 ≤ 256 * (P₂ / φ(P₂))` and `∑ u ∈ U_b, 1 / u ≤ P₂ / φ(P₂)` via
the convergent Euler product over `primesUpTo (2 ^ a₂)`, completely eliminating `(b + 1)`
from BOTH `h_quad` and `h_tail` so that both are strictly LINEAR in `m + 1`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_b_free_euler_aux
    {m a₂ b M₂ : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hP₂_le :
      let P₂ := ∏ q ∈ primesUpTo (2 ^ a₂), q
      ((P₂ : ℝ) / (P₂.totient : ℝ)) ≤ (M₂ : ℝ))
    (h_quad : 4076863488 * (m + 1) * M₂ ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * M₂ ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ 1)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₂_b := (Finset.Icc 1 (2 ^ b)).filter (fun u => u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let P₁ := ∏ q ∈ primesUpTo (2 ^ 1), q
  let P₂ := ∏ q ∈ primesUpTo (2 ^ a₂), q
  let j := a₂ / 9
  let z := 2 ^ (2 * j)
  dsimp at hP₂_le
  have hP₁_le : ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ ((2 : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_le_two
  have hja₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.div_le_self a₂ 9)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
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
  have hj2_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
  have ha₂_pos : (0 : ℝ) < ((2 ^ a₂ : ℕ) : ℝ) := by positivity
  have hj_nat : a₂ + 2 ≤ 9 * (j + 2) := by dsimp [j]; omega
  have hj_sq_nat : (a₂ + 2) ^ 2 ≤ 81 * (j + 2) ^ 2 := by
    calc
      (a₂ + 2) ^ 2 ≤ (9 * (j + 2)) ^ 2 := Nat.pow_le_pow_left hj_nat 2
      _ = 81 * (j + 2) ^ 2 := by ring
  have hj_sq_real : ((a₂ : ℝ) + 2) ^ 2 ≤ 81 * ((j : ℝ) + 2) ^ 2 := by
    exact_mod_cast hj_sq_nat
  have hUb_sub_S₂ : U_b ⊆ S₂_b := by
    intro u hu
    dsimp [U_b, S₂_b] at hu ⊢
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.2⟩
  have hP₂_pos : 0 < P₂ :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hP₂_pf : P₂.primeFactors = primesUpTo (2 ^ a₂) :=
    Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (M₂ : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub_S₂ (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_primeFactors_subset_inv_le_div_totient
      (2 ^ b) (primesUpTo (2 ^ a₂)) hP₂_pos (le_of_eq hP₂_pf.symm)).trans hP₂_le
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤ 256 * (M₂ : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub_S₂ (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_primesUpTo_div_totient_sq_le_mul_div_totient
      (2 ^ b) (2 ^ a₂)).trans (mul_le_mul_of_nonneg_left hP₂_le (by positivity))
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
            (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
          2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_mono_nat :
        (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) ≤
          ∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.card_le_card (roughMultiplierSieveSet_subset_of_le_w hw_pos)
    have h_mono_real :
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          ∑ k ∈ K, ((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card : ℝ) := by
      exact_mod_cast h_mono_nat
    exact h_mono_real.trans
      (sum_roughMultiplierSieveSet_one_mul_le_euler_selberg
        (x := x) hu1 Nat.one_le_two_pow hu_rough hja₂ (le_rfl : 2 ^ (2 * j) ≤ z))
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (M₂ : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₂ : ℝ) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b,
            4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
              (x : ℝ) / ((j : ℝ) + 2) ^ 2) =
          (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
              (256 * (M₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (M₂ : ℝ) * (x : ℝ) /
              ((j : ℝ) + 2) ^ 2 := by ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) *
              (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (M₂ : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ^ 2 ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj2_pos (by positivity)]
    have h_quad_real :
        4076863488 * ((m : ℝ) + 1) * (M₂ : ℝ) ≤ ((a₂ : ℝ) + 2) ^ 2 := by
      exact_mod_cast h_quad
    have h_quad_P₁ :
        2038431744 * ((m : ℝ) + 1) * (M₂ : ℝ) * ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤
          81 * ((j : ℝ) + 2) ^ 2 := by
      calc
        2038431744 * ((m : ℝ) + 1) * (M₂ : ℝ) * ((P₁ : ℝ) / (P₁.totient : ℝ))
          ≤ 2038431744 * ((m : ℝ) + 1) * (M₂ : ℝ) * ((2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hP₁_le (by positivity)
        _ = 4076863488 * ((m : ℝ) + 1) * (M₂ : ℝ) := by push_cast; ring
        _ ≤ ((a₂ : ℝ) + 2) ^ 2 := h_quad_real
        _ ≤ 81 * ((j : ℝ) + 2) ^ 2 := hj_sq_real
    have h_mul := mul_le_mul_of_nonneg_right h_quad_P₁ hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₂ : ℝ) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * M₂ * z ^ 4 ≤ 2 ^ a₂ := by
      calc
        48 * (m + 1) * M₂ * z ^ 4
          ≤ 2 ^ (a₂ / 9) * (2 ^ (2 * (a₂ / 9))) ^ 4 :=
            Nat.mul_le_mul_right _ h_tail
        _ = 2 ^ (9 * (a₂ / 9)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a₂ 9)
    have h_pow_real :
        48 * ((m : ℝ) + 1) * (M₂ : ℝ) * (z : ℝ) ^ 4 ≤ ((2 ^ a₂ : ℕ) : ℝ) := by
      exact_mod_cast h_pow_nat
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₂ : ℝ) =
          (2 * (M₂ : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / ((2 ^ a₂ : ℕ) : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_pow_real hx_pos.le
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

/-- Pure-`ℕ` `(b + 1)`-Free Euler-Product Theorem for `roughCofactorShiftedPrimes`
(linear in `m + 1` in both `h_quad` and `h_tail`!) -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_b_free_euler
    {m a₂ b l₂ : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hal₂ : a₂ + 1 ≤ 2 ^ l₂)
    (h_quad : 4076863488 * (m + 1) * 3 ^ (36 * (l₂ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * 3 ^ (36 * (l₂ + 1)) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card :=
  roughCofactorShiftedPrimes_card_ge_of_u_summed_b_free_euler_aux
    hm ha₂ hb_le (div_totient_prod_primesUpTo_two_pow_le hal₂) h_quad h_tail

/-- Pure-`ℕ` `(b + 1)`-Free Euler-Product Theorem for `smoothShiftedPrimes`
(linear in `m + 1` in both `h_quad` and `h_tail`!) -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_b_free_euler
    {m a₂ l₂ : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hal₂ : a₂ + 1 ≤ 2 ^ l₂)
    (h_quad : 4076863488 * (m + 1) * 3 ^ (36 * (l₂ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * 3 ^ (36 * (l₂ + 1)) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_b_free_euler
      hm ha₂ hb_le hal₂ h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Explicit `l₁`-Free, `l₂`-Free Euler-Product Bound on `primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)`:
for any `a₁, a₂, d : ℕ` with `a₂ ≤ 2 ^ d * a₁`,
`P₁₂ / P₁₂.totient ≤ 3 ^ (36 * d)` where `P₁₂ = ∏ q ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), q`
(depends ONLY on the doubling ratio `d`, completely independent of `a₁, a₂, l₁, l₂, b, m`!). -/
theorem div_totient_prod_sdiff_primesUpTo_two_pow_le_of_le_two_pow_mul
    {a₁ a₂ d : ℕ} (ha₂_d : a₂ ≤ 2 ^ d * a₁) :
    let P₁₂ := ∏ q ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), q
    ((P₁₂ : ℝ) / (P₁₂.totient : ℝ)) ≤ ((3 ^ (36 * d) : ℕ) : ℝ) := by
  intro P₁₂
  have h_primes : ∀ q ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), q.Prime :=
    fun q hq => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  have h_exp := div_totient_prod_primes_le_exp_sum_inv
    (primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)) h_primes
  dsimp at h_exp
  have h_sum := sum_sdiff_primesUpTo_two_pow_inv_le_mul_of_le_two_pow_mul ha₂_d
  have h_2sum :
      2 * (∑ q ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (q : ℝ)) ≤
        ((36 * d : ℕ) : ℝ) := by
    push_cast
    linarith
  have h_exp_le :
      Real.exp (2 * ∑ q ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), (1 : ℝ) / (q : ℝ)) ≤
        Real.exp (((36 * d : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr h_2sum
  have h_exp_pow :
      Real.exp (((36 * d : ℕ) : ℝ)) = (Real.exp 1) ^ (36 * d) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h_e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h_pow3 :
      (Real.exp 1) ^ (36 * d) ≤ ((3 ^ (36 * d) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h_e3 (36 * d)
  exact h_exp.trans (h_exp_le.trans (h_exp_pow.trans_le h_pow3))

/-- Auxiliary `M₁₂`-parameterized `u`-Summed Sdiff-Euler Harmonic-Cancellation Theorem
for `roughCofactorShiftedPrimes`:
combines `sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U` with
`sum_roughMultiplierSieveSet_w_mul_le_harmonic_cancel_selberg` and the convergent Euler product
on `primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_aux
    {m a₁ a₂ b j M z M₁₂ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hja₂ : j ≤ a₂) (hjM : 2 ^ j ≤ M) (hbM : 2 ^ b ≤ M) (hMz : M * M ≤ z)
    (hP₁₂_le :
      let P₁₂ := ∏ q ∈ primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁), q
      ((P₁₂ : ℝ) / (P₁₂.totient : ℝ)) ≤ (M₁₂ : ℝ))
    (h_quad : 12582912 * (m + 1) * M₁₂ ≤ j + 2)
    (h_tail : 48 * (m + 1) * M₁₂ * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₁₂ := primesUpTo (2 ^ a₂) \ primesUpTo (2 ^ a₁)
  let U_sdiff := (Finset.Icc 1 (2 ^ b)).filter (fun u => u.primeFactors ⊆ S₁₂)
  let P₁₂ := ∏ q ∈ S₁₂, q
  dsimp at hP₁₂_le
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hjy₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) hja₂
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hw_real_pos : (0 : ℝ) < (w : ℝ) := by dsimp [w]; positivity
  have hUb_eq : U_b = U_sdiff := by
    ext u
    dsimp [U_b, U_sdiff, S₁₂]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.subset_sdiff]
    tauto
  have hP₁₂_pos : 0 < P₁₂ :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hP₁₂_pf : P₁₂.primeFactors = S₁₂ :=
    Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (M₁₂ : ℝ) := by
    rw [hUb_eq]
    exact (sum_Icc_filter_primeFactors_subset_inv_le_div_totient
      (2 ^ b) S₁₂ hP₁₂_pos (le_of_eq hP₁₂_pf.symm)).trans hP₁₂_le
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤ 256 * (M₁₂ : ℝ) := by
    rw [hUb_eq]
    exact (sum_Icc_filter_smooth_div_totient_sq_le_mul_div_totient
      (2 ^ b) S₁₂ hP₁₂_pos (le_of_eq hP₁₂_pf.symm)).trans
      (mul_le_mul_of_nonneg_left hP₁₂_le (by positivity))
  have hK_le_M : min (x / w) (x / 2 ^ a₂) ≤ M := by
    have h_xw : x / w = 2 ^ b := by
      dsimp [x, w]
      rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
      congr 1
      omega
    have h_min : min (x / w) (x / 2 ^ a₂) ≤ 2 ^ b := by
      rw [← h_xw]
      exact min_le_left _ _
    exact h_min.trans hbM
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) +
            2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_min_u : min (x / (u * w)) (x / (u * 2 ^ a₂)) ≤ M := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu1) (by omega)
      have h_uy : x / (u * 2 ^ a₂) ≤ x / 2 ^ a₂ :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left (2 ^ a₂) hu1) Nat.one_le_two_pow
      exact (min_le_min h_uw h_uy).trans hK_le_M
    exact sum_roughMultiplierSieveSet_w_mul_le_harmonic_cancel_selberg
      hu1 hw_pos hy₁₂ hu_rough hjy₂ hjM hMz h_min_u
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        524288 * (M₁₂ : ℝ) * (x : ℝ) / ((j : ℝ) + 2) +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (M₁₂ : ℝ) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b, 2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2)) =
          (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (256 * (M₁₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 524288 * (M₁₂ : ℝ) * (x : ℝ) / ((j : ℝ) + 2) := by ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      524288 * (M₁₂ : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj_pos (by positivity)]
    have h_quad_real : 12582912 * ((m : ℝ) + 1) * (M₁₂ : ℝ) ≤ (j : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (M₁₂ : ℝ) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_tail_real : 48 * ((m : ℝ) + 1) * (M₁₂ : ℝ) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by
      dsimp [w]
      exact_mod_cast h_tail
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (M₁₂ : ℝ) =
          (2 * (M₁₂ : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ hw_real_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- Closed-Form (`l₁, l₂, M₁, M₂, U_sum, L, M, z, t, b + 1`-Free!) Sdiff-Euler Harmonic-Cancellation
Theorem for `roughCofactorShiftedPrimes`:
instantiates `roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_aux`
at `j = min b a₂`, `M = 2 ^ b`, `z = 2 ^ (2 * b)`, and `M₁₂ = 3 ^ (36 * d)` where `a₂ ≤ 2 ^ d * a₁`,
eliminating `l₁, l₂, M₁, M₂, U_sum, L, M, z, t, 4 ^ t, (18 * d + 1) ^ t, b + 1` simultaneously! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_closed
    {m a₁ a₂ b d : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : 9 * b ≤ 2 * m + 1)
    (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_quad : 12582912 * (m + 1) * 3 ^ (36 * d) ≤ min b a₂ + 2)
    (h_tail : 48 * (m + 1) * 3 ^ (36 * d) ≤ 2 ^ (2 * m + 1 - 9 * b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let j := min b a₂
  let M := 2 ^ b
  let z := 2 ^ (2 * b)
  have hb_le' : b ≤ 2 * m + 1 := by omega
  have hja₂ : j ≤ a₂ := min_le_right b a₂
  have hjM : 2 ^ j ≤ M := Nat.pow_le_pow_right (by decide) (min_le_left b a₂)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have h_tail' : 48 * (m + 1) * 3 ^ (36 * d) * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    calc
      48 * (m + 1) * 3 ^ (36 * d) * z ^ 4
        ≤ 2 ^ (2 * m + 1 - 9 * b) * (2 ^ (2 * b)) ^ 4 :=
          Nat.mul_le_mul_right _ h_tail
      _ = 2 ^ (2 * m + 1 - b) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_aux
    hm ha₁ ha₁₂ hb_le' hja₂ hjM le_rfl hMz
    (div_totient_prod_sdiff_primesUpTo_two_pow_le_of_le_two_pow_mul ha₂_d) h_quad h_tail'

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_sdiff_euler_harmonic_cancel_closed
    {m a₁ a₂ b d m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : 9 * b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (ha₂_d : a₂ ≤ 2 ^ d * a₁)
    (h_quad : 12582912 * (m + 1) * 3 ^ (36 * d) ≤ min b a₂ + 2)
    (h_tail : 48 * (m + 1) * 3 ^ (36 * d) ≤ 2 ^ (2 * m + 1 - 9 * b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_closed
      hm ha₁ ha₁₂ hb_le ha₂_d h_quad h_tail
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

/-- Closed-Form (`l₁, l₂, M₁, M₂, 3 ^ 36, U_sum, L, M, z, t, d, b + 1`-Free!) Sub-Critical
Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
when `36 * (a₂ - a₁) ≤ a₁ + 2`, `div_totient_prod_sdiff_primesUpTo_two_pow_le` bounds
`P₁₂ / P₁₂.totient ≤ 3`, giving `37748736 * (m + 1) ≤ min b a₂ + 2` with zero exponential
constants! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_subcritical_harmonic_cancel_closed
    {m a₁ a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : 9 * b ≤ 2 * m + 1)
    (h_win : 36 * (a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ min b a₂ + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - 9 * b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let j := min b a₂
  let M := 2 ^ b
  let z := 2 ^ (2 * b)
  have hb_le' : b ≤ 2 * m + 1 := by omega
  have hja₂ : j ≤ a₂ := min_le_right b a₂
  have hjM : 2 ^ j ≤ M := Nat.pow_le_pow_right (by decide) (min_le_left b a₂)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have h_win' : 36 * (a₂ - a₁) ≤ 1 * (a₁ + 2) := by linarith
  have hP₁₂ := div_totient_prod_sdiff_primesUpTo_two_pow_le ha₁₂ h_win'
  rw [pow_one] at hP₁₂
  have h_quad' : 12582912 * (m + 1) * 3 ≤ j + 2 := by dsimp [j]; linarith
  have h_tail' : 48 * (m + 1) * 3 * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    have h_144 : 48 * (m + 1) * 3 = 144 * (m + 1) := by ring
    rw [h_144]
    calc
      144 * (m + 1) * z ^ 4
        ≤ 2 ^ (2 * m + 1 - 9 * b) * (2 ^ (2 * b)) ^ 4 :=
          Nat.mul_le_mul_right _ h_tail
      _ = 2 ^ (2 * m + 1 - b) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_sdiff_euler_harmonic_cancel_aux
    hm ha₁ ha₁₂ hb_le' hja₂ hjM le_rfl hMz hP₁₂ h_quad' h_tail'

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_subcritical_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_subcritical_harmonic_cancel_closed
    {m a₁ a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : 9 * b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_win : 36 * (a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ min b a₂ + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - 9 * b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_subcritical_harmonic_cancel_closed
      hm ha₁ ha₁₂ hb_le h_win h_quad h_tail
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

/-- Active-Window (`a₂`-Decoupled!) `u`-Summed Sdiff-Euler Harmonic-Cancellation Theorem
for `roughCofactorShiftedPrimes`:
uses the fact that every `u ∈ U_b` satisfies `u ≤ 2 ^ b` and hence
`u.primeFactors ⊆ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁)`, completely decoupling `a₂`
from the Euler product `P₁_b = ∏ q ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), q`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_sdiff_harmonic_cancel_aux
    {m a₁ a₂ b j M z M₁_b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hja₂ : j ≤ a₂) (hjM : 2 ^ j ≤ M) (hbM : 2 ^ b ≤ M) (hMz : M * M ≤ z)
    (hP₁_b_le :
      let P₁_b := ∏ q ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), q
      ((P₁_b : ℝ) / (P₁_b.totient : ℝ)) ≤ (M₁_b : ℝ))
    (h_quad : 12582912 * (m + 1) * M₁_b ≤ j + 2)
    (h_tail : 48 * (m + 1) * M₁_b * z ^ 4 ≤ 2 ^ (2 * m + 1 - b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₁_b := primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁)
  let U_sdiff := (Finset.Icc 1 (2 ^ b)).filter (fun u => u.primeFactors ⊆ S₁_b)
  let P₁_b := ∏ q ∈ S₁_b, q
  dsimp at hP₁_b_le
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hjy₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) hja₂
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hw_real_pos : (0 : ℝ) < (w : ℝ) := by dsimp [w]; positivity
  have hUb_sub : U_b ⊆ U_sdiff := by
    intro u hu
    dsimp [U_b, U_sdiff, S₁_b] at hu ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    refine ⟨hu.1, Finset.subset_sdiff.mpr ⟨?_, hu.2.1⟩⟩
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu : p ≤ u := Nat.le_of_dvd hu.1.1 (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, hpu.trans hu.1.2⟩, hp_prime⟩
  have hP₁_b_pos : 0 < P₁_b :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hP₁_b_pf : P₁_b.primeFactors = S₁_b :=
    Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_primeFactors_subset_inv_le_div_totient
      (2 ^ b) S₁_b hP₁_b_pos (le_of_eq hP₁_b_pf.symm)).trans hP₁_b_le
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤ 256 * (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_smooth_div_totient_sq_le_mul_div_totient
      (2 ^ b) S₁_b hP₁_b_pos (le_of_eq hP₁_b_pf.symm)).trans
      (mul_le_mul_of_nonneg_left hP₁_b_le (by positivity))
  have hK_le_M : min (x / w) (x / 2 ^ a₂) ≤ M := by
    have h_xw : x / w = 2 ^ b := by
      dsimp [x, w]
      rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
      congr 1
      omega
    have h_min : min (x / w) (x / 2 ^ a₂) ≤ 2 ^ b := by
      rw [← h_xw]
      exact min_le_left _ _
    exact h_min.trans hbM
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) +
            2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_min_u : min (x / (u * w)) (x / (u * 2 ^ a₂)) ≤ M := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu1) (by omega)
      have h_uy : x / (u * 2 ^ a₂) ≤ x / 2 ^ a₂ :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left (2 ^ a₂) hu1) Nat.one_le_two_pow
      exact (min_le_min h_uw h_uy).trans hK_le_M
    exact sum_roughMultiplierSieveSet_w_mul_le_harmonic_cancel_selberg
      hu1 hw_pos hy₁₂ hu_rough hjy₂ hjM hMz h_min_u
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        524288 * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b, 2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2)) =
          (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (256 * (M₁_b : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 524288 * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) := by ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (w : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      524288 * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj_pos (by positivity)]
    have h_quad_real : 12582912 * ((m : ℝ) + 1) * (M₁_b : ℝ) ≤ (j : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (M₁_b : ℝ) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_tail_real : 48 * ((m : ℝ) + 1) * (M₁_b : ℝ) * (z : ℝ) ^ 4 ≤ (w : ℝ) := by
      dsimp [w]
      exact_mod_cast h_tail
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / (w : ℝ)) * (M₁_b : ℝ) =
          (2 * (M₁_b : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / (w : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ hw_real_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- Active-Window (`a₂`-Decoupled!) Closed-Form Sub-Critical Harmonic-Cancellation Theorem
for `roughCofactorShiftedPrimes`:
requires only `36 * (b - a₁) ≤ a₁ + 2` (NOT `36 * (a₂ - a₁) ≤ a₁ + 2`!), allowing `a₂` to be
chosen as large as `2 * m + 1 - b` so `roughCofactorShiftedPrimes` specializes directly to
`smoothShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed
    {m a₁ a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : 9 * b ≤ 2 * m + 1)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ min b a₂ + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - 9 * b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let j := min b a₂
  let M := 2 ^ b
  let z := 2 ^ (2 * b)
  have hb_le' : b ≤ 2 * m + 1 := by omega
  have hja₂ : j ≤ a₂ := min_le_right b a₂
  have hjM : 2 ^ j ≤ M := Nat.pow_le_pow_right (by decide) (min_le_left b a₂)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have h_win' : 36 * (b - a₁) ≤ 1 * (a₁ + 2) := by linarith
  have hP₁_b := div_totient_prod_sdiff_primesUpTo_two_pow_le ha₁_b h_win'
  rw [pow_one] at hP₁_b
  have h_quad' : 12582912 * (m + 1) * 3 ≤ j + 2 := by dsimp [j]; linarith
  have h_tail' : 48 * (m + 1) * 3 * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    have h_144 : 48 * (m + 1) * 3 = 144 * (m + 1) := by ring
    rw [h_144]
    calc
      144 * (m + 1) * z ^ 4
        ≤ 2 ^ (2 * m + 1 - 9 * b) * (2 ^ (2 * b)) ^ 4 :=
          Nat.mul_le_mul_right _ h_tail
      _ = 2 ^ (2 * m + 1 - b) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_active_sdiff_harmonic_cancel_aux
    hm ha₁ ha₁₂ hb_le' hja₂ hjM le_rfl hMz hP₁_b h_quad' h_tail'

/-- Active-Window (`a₂`-Decoupled!) Closed-Form Sub-Critical Harmonic-Cancellation Theorem
for `smoothShiftedPrimes`:
because `a₂` is decoupled from `36 * (b - a₁) ≤ a₁ + 2` and `9 * b ≤ 2 * m + 1`, any
`a₂ ≥ 2 * m + 1 - b` yields `w = 2 ^ (2 * m + 1 - b) ≤ 2 ^ a₂`, so
`roughCofactorShiftedPrimes` is contained in `smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed
    {m a₁ a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ b)
    (hb_le : 9 * b ≤ 2 * m + 1) (ha₂_ge : 2 * m + 1 - b ≤ a₂)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ b + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - 9 * b)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_a₂ : b ≤ a₂ := by omega
  have ha₁₂ : a₁ ≤ a₂ := ha₁_b.trans hb_a₂
  have h_min : min b a₂ = b := min_eq_left hb_a₂
  have h_quad_min : 37748736 * (m + 1) ≤ min b a₂ + 2 := by
    rw [h_min]
    exact h_quad
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed
      hm ha₁ ha₁_b ha₁₂ hb_le h_win h_quad_min h_tail
  have h_pow_le : 2 ^ (2 * m + 1 - b) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) ha₂_ge
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_active_subcritical_harmonic_cancel_closed
    {m a₁ a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : 9 * b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ min b a₂ + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - 9 * b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed
      hm ha₁ ha₁_b ha₁₂ hb_le h_win h_quad h_tail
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
`smoothShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_active_subcritical_harmonic_cancel_closed
    {m a₁ a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁_b : a₁ ≤ b)
    (hb_le : 9 * b ≤ 2 * m + 1) (ha₂_ge : 2 * m + 1 - b ≤ a₂)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ b + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - 9 * b))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_active_subcritical_harmonic_cancel_closed
      hm ha₁ ha₁_b hb_le ha₂_ge h_win h_quad h_tail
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

/-- Auxiliary `(M₁, M₁_b)`-parameterized Active-Window `u`-Summed Euler-Product Theorem
for `roughCofactorShiftedPrimes`:
eliminates `hb_pow : b ≤ 2 ^ a₁`, `(b + 1)`, `9 * b ≤ 2 * m + 1`, `4 ^ t`, `(18 * d + 1) ^ t`,
`t`, `d`, `L`, `M`, `z`, and `U_sum` simultaneously! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_sdiff_euler_free_aux
    {m a₁ a₂ b M₁ M₁_b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hP₁_le :
      let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
      ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ (M₁ : ℝ))
    (hP₁_b_le :
      let P₁_b := ∏ q ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), q
      ((P₁_b : ℝ) / (P₁_b.totient : ℝ)) ≤ (M₁_b : ℝ))
    (h_quad : 2038431744 * (m + 1) * M₁_b * M₁ ≤ (a₂ + 2) ^ 2)
    (h_tail : 48 * (m + 1) * M₁_b ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₁_b := primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁)
  let U_sdiff := (Finset.Icc 1 (2 ^ b)).filter (fun u => u.primeFactors ⊆ S₁_b)
  let P₁ := ∏ q ∈ primesUpTo (2 ^ a₁), q
  let P₁_b := ∏ q ∈ S₁_b, q
  let j := a₂ / 9
  let z := 2 ^ (2 * j)
  dsimp at hP₁_le hP₁_b_le
  have hja₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.div_le_self a₂ 9)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hj2_pos : (0 : ℝ) < ((j : ℝ) + 2) ^ 2 := by positivity
  have ha₂_pos : (0 : ℝ) < ((2 ^ a₂ : ℕ) : ℝ) := by positivity
  have hj_nat : a₂ + 2 ≤ 9 * (j + 2) := by dsimp [j]; omega
  have hj_sq_nat : (a₂ + 2) ^ 2 ≤ 81 * (j + 2) ^ 2 := by
    calc
      (a₂ + 2) ^ 2 ≤ (9 * (j + 2)) ^ 2 := Nat.pow_le_pow_left hj_nat 2
      _ = 81 * (j + 2) ^ 2 := by ring
  have hj_sq_real : ((a₂ : ℝ) + 2) ^ 2 ≤ 81 * ((j : ℝ) + 2) ^ 2 := by
    exact_mod_cast hj_sq_nat
  have hUb_sub : U_b ⊆ U_sdiff := by
    intro u hu
    dsimp [U_b, U_sdiff, S₁_b] at hu ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    refine ⟨hu.1, Finset.subset_sdiff.mpr ⟨?_, hu.2.1⟩⟩
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu : p ≤ u := Nat.le_of_dvd hu.1.1 (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, hpu.trans hu.1.2⟩, hp_prime⟩
  have hP₁_b_pos : 0 < P₁_b :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hP₁_b_pf : P₁_b.primeFactors = S₁_b :=
    Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_primeFactors_subset_inv_le_div_totient
      (2 ^ b) S₁_b hP₁_b_pos (le_of_eq hP₁_b_pf.symm)).trans hP₁_b_le
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤ 256 * (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_smooth_div_totient_sq_le_mul_div_totient
      (2 ^ b) S₁_b hP₁_b_pos (le_of_eq hP₁_b_pf.symm)).trans
      (mul_le_mul_of_nonneg_left hP₁_b_le (by positivity))
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
            (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
          2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_mono_nat :
        (∑ k ∈ K, (roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card) ≤
          ∑ k ∈ K, (roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.card_le_card (roughMultiplierSieveSet_subset_of_le_w hw_pos)
    have h_mono_real :
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          ∑ k ∈ K, ((roughMultiplierSieveSet x 1 (2 ^ a₂) (k * u)).card : ℝ) := by
      exact_mod_cast h_mono_nat
    exact h_mono_real.trans
      (sum_roughMultiplierSieveSet_one_mul_le_euler_selberg
        (x := x) hu1 Nat.one_le_two_pow hu_rough hja₂ (le_rfl : 2 ^ (2 * j) ≤ z))
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ^ 2 +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b,
            4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * ((u : ℝ) / (u.totient : ℝ) ^ 2) *
              (x : ℝ) / ((j : ℝ) + 2) ^ 2) =
          (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (x : ℝ) / ((j : ℝ) + 2) ^ 2) *
              (256 * (M₁_b : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (M₁_b : ℝ) * (x : ℝ) /
              ((j : ℝ) + 2) ^ 2 := by ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) *
              (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      1048576 * ((P₁ : ℝ) / (P₁.totient : ℝ)) * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ^ 2 ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj2_pos (by positivity)]
    have h_quad_real :
        2038431744 * ((m : ℝ) + 1) * (M₁_b : ℝ) * (M₁ : ℝ) ≤
          ((a₂ : ℝ) + 2) ^ 2 := by
      exact_mod_cast h_quad
    have h_quad_P₁ :
        2038431744 * ((m : ℝ) + 1) * (M₁_b : ℝ) * ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤
          81 * ((j : ℝ) + 2) ^ 2 := by
      calc
        2038431744 * ((m : ℝ) + 1) * (M₁_b : ℝ) * ((P₁ : ℝ) / (P₁.totient : ℝ))
          ≤ 2038431744 * ((m : ℝ) + 1) * (M₁_b : ℝ) * (M₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hP₁_le (by positivity)
        _ ≤ ((a₂ : ℝ) + 2) ^ 2 := h_quad_real
        _ ≤ 81 * ((j : ℝ) + 2) ^ 2 := hj_sq_real
    have h_mul := mul_le_mul_of_nonneg_right h_quad_P₁ hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₁_b : ℝ) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * M₁_b * z ^ 4 ≤ 2 ^ a₂ := by
      calc
        48 * (m + 1) * M₁_b * z ^ 4
          ≤ 2 ^ (a₂ / 9) * (2 ^ (2 * (a₂ / 9))) ^ 4 :=
            Nat.mul_le_mul_right _ h_tail
        _ = 2 ^ (9 * (a₂ / 9)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a₂ 9)
    have h_pow_real :
        48 * ((m : ℝ) + 1) * (M₁_b : ℝ) * (z : ℝ) ^ 4 ≤ ((2 ^ a₂ : ℕ) : ℝ) := by
      exact_mod_cast h_pow_nat
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₁_b : ℝ) =
          (2 * (M₁_b : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / ((2 ^ a₂ : ℕ) : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_pow_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- `hb_pow : b ≤ 2 ^ a₁`-Free, `(b + 1)`-Free, `9 * b ≤ 2 * m + 1`-Free Active-Window
Sub-Critical Euler-Product Theorem for `roughCofactorShiftedPrimes`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free
    {m a₁ a₂ b l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 6115295232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have h_win' : 36 * (b - a₁) ≤ 1 * (a₁ + 2) := by linarith
  have hP₁_b := div_totient_prod_sdiff_primesUpTo_two_pow_le ha₁_b h_win'
  rw [pow_one] at hP₁_b
  have h_quad' : 2038431744 * (m + 1) * 3 * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2 := by
    calc
      2038431744 * (m + 1) * 3 * 3 ^ (36 * (l₁ + 1))
        = 6115295232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) := by ring
      _ ≤ (a₂ + 2) ^ 2 := h_quad
  have h_tail' : 48 * (m + 1) * 3 ≤ 2 ^ (a₂ / 9) := by linarith
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_active_sdiff_euler_free_aux
    hm ha₁ ha₁₂ hb_le (div_totient_prod_primesUpTo_two_pow_le hal₁) hP₁_b h_quad' h_tail'

/-- `hb_pow : 2 * m + 1 - a₂ ≤ 2 ^ a₁`-Free, `(b + 1)`-Free Active-Window Sub-Critical
Euler-Product Theorem for `smoothShiftedPrimes`! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free
    {m a₁ a₂ l₁ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ 2 * m + 1 - a₂) (ha₁₂ : a₁ ≤ a₂)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 6115295232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free
      hm ha₁ ha₁_b ha₁₂ hb_le hal₁ h_win h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free`! -/
theorem exists_totient_fiber_gt_of_u_summed_active_subcritical_euler_free
    {m a₁ a₂ b l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 6115295232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free
      hm ha₁ ha₁_b ha₁₂ hb_le hal₁ h_win h_quad h_tail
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
`smoothShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_active_subcritical_euler_free
    {m a₁ a₂ l₁ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁_b : a₁ ≤ 2 * m + 1 - a₂) (ha₁₂ : a₁ ≤ a₂)
    (hal₁ : a₁ + 1 ≤ 2 ^ l₁)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 6115295232 * (m + 1) * 3 ^ (36 * (l₁ + 1)) ≤ (a₂ + 2) ^ 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_active_subcritical_euler_free
      hm ha₁ ha₁_b ha₁₂ hal₁ h_win h_quad h_tail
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

/-- Unconstrained-`b` (`M = 2 ^ (max b j)`, `z = 2 ^ (2 * max b j)`) Active-Window Closed-Form
Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
decouples `j ≤ a₂` in `37748736 * (m + 1) ≤ j + 2` from `b` (allowing `b` to be arbitrarily small
or large without requiring `37748736 * (m + 1) ≤ b + 2`)! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_max_harmonic_cancel_closed
    {m a₁ a₂ b j : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ j + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let M := 2 ^ (max b j)
  let z := 2 ^ (2 * max b j)
  have hb_le : b ≤ 2 * m + 1 := by omega
  have hjM : 2 ^ j ≤ M := Nat.pow_le_pow_right (by decide) (le_max_right b j)
  have hbM : 2 ^ b ≤ M := Nat.pow_le_pow_right (by decide) (le_max_left b j)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have h_win' : 36 * (b - a₁) ≤ 1 * (a₁ + 2) := by linarith
  have hP₁_b := div_totient_prod_sdiff_primesUpTo_two_pow_le ha₁_b h_win'
  rw [pow_one] at hP₁_b
  have h_quad' : 12582912 * (m + 1) * 3 ≤ j + 2 := by linarith
  have h_tail' : 48 * (m + 1) * 3 * z ^ 4 ≤ 2 ^ (2 * m + 1 - b) := by
    have h_144 : 48 * (m + 1) * 3 = 144 * (m + 1) := by ring
    rw [h_144]
    calc
      144 * (m + 1) * z ^ 4
        ≤ 2 ^ (2 * m + 1 - b - 8 * max b j) * (2 ^ (2 * max b j)) ^ 4 :=
          Nat.mul_le_mul_right _ h_tail
      _ = 2 ^ (2 * m + 1 - b) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_active_sdiff_harmonic_cancel_aux
    hm ha₁ ha₁₂ hb_le hja₂ hjM hbM hMz hP₁_b h_quad' h_tail'

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_active_max_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_active_max_harmonic_cancel_closed
    {m a₁ a₂ b j m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ j + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_max_harmonic_cancel_closed
      hm ha₁ ha₁_b ha₁₂ hja₂ hbj_le h_win h_quad h_tail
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

/-- `y₂`-Denominator Smooth-Harmonic-Cancellation Selberg Bound at node `u`:
uses `K ≤ x / (u * y₂)` (`min_le_right`) for `K_min.card` while keeping
`hK_le_M : min (x / (u * w)) (x / (u * y₂)) ≤ M` for `K_min ⊆ S₁(M)`,
putting `y₂` in the denominator of the error term `2 * x * z ^ 4 / (u * y₂)`
and eliminating `3 ^ (36 * (l₁ + 1))` and `9 * b ≤ 2 * m + 1` simultaneously! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_y₂_harmonic_cancel_selberg
    {x w y₁ y₂ u j M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hy₁₂ : y₁ ≤ y₂)
    (hu_rough : Disjoint u.primeFactors (primesUpTo y₁))
    (hjy₂ : 2 ^ j ≤ y₂) (hjM : 2 ^ j ≤ M) (hMz : M * M ≤ z)
    (hK_le_M : min (x / (u * w)) (x / (u * y₂)) ≤ M) :
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) +
        2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (y₂ : ℝ)) := by
  have hy₂_pos : 1 ≤ y₂ := Nat.one_le_two_pow.trans hjy₂
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow.trans hjM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo y₁)
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let S₁ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₁)
  have h_eq_nat := sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := y₁) hu hw hy₂_pos
  have h_eq_real :
      (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo y₁),
        ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) =
      ∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ) := by
    exact_mod_cast h_eq_nat
  rw [h_eq_real]
  have h1_mem_S₁ : 1 ∈ S₁ := by
    dsimp [S₁]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hM_pos⟩, by simp⟩
  have hS₁_pos : 0 < ∑ m ∈ S₁, (1 : ℝ) / (m : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (fun _ _ => by positivity) h1_mem_S₁
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have hS₁_le_S₂ : (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) ≤ ∑ m ∈ S₂, (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro m hm
    dsimp [S₁, S₂] at hm ⊢
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.trans (primesUpTo_mono hy₁₂)⟩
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
      (((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) ≤
        (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 := by
    rw [sq]
    exact mul_le_mul h_dyadic_le_S₂ hS₁_le_S₂ hS₁_pos.le (by positivity)
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have h_term :
      (∑ k ∈ K_min, ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
        ∑ k ∈ K_min,
          ((8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
              (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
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
          ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ))) ≤
          ((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h_prod_S₂ hku_tot_pos.le
    have h_lhs_denom_pos :
        0 < ((k * u).totient : ℝ) ^ 2 *
          ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ))) := by positivity
    calc
      4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
          (((k * u).totient : ℝ) ^ 2 * (∑ m ∈ S₂, (1 : ℝ) / (m : ℝ)) ^ 2)
        ≤ 4 * ((k * u : ℕ) : ℝ) * (x : ℝ) /
            (((k * u).totient : ℝ) ^ 2 *
              ((((j : ℝ) + 2) / 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) :=
          div_le_div_of_nonneg_left (by positivity) h_lhs_denom_pos h_denom_le
      _ = (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
            ((k : ℝ) / (k.totient : ℝ) ^ 2) := by
          rw [h_tot]
          push_cast
          field_simp [hk_tot_pos.ne', hu_tot_pos.ne', hj_pos.ne', hS₁_pos.ne']
          ring
  refine le_trans h_term ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    have h_sub_K : K_min ⊆ S₁ := by
      intro m hm
      dsimp [K_min, S₁] at hm ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1, hm.1.2.trans hK_le_M⟩, hm.2⟩
    have h_sum_K_le :
        (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2) ≤
          256 * ∑ m ∈ S₁, (1 : ℝ) / (m : ℝ) := by
      refine (sum_Icc_filter_smooth_div_totient_sq_le_mul_sum_inv (primesUpTo y₁) K).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg h_sub_K (fun _ _ _ => by positivity))
        (by positivity)
    calc
      (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
          (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
          (∑ k ∈ K_min, (k : ℝ) / (k.totient : ℝ) ^ 2)
        ≤ (8 * (x : ℝ) * ((u : ℝ) / (u.totient : ℝ) ^ 2) /
            (((j : ℝ) + 2) * (∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)))) *
            (256 * ∑ m ∈ S₁, (1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h_sum_K_le (by positivity)
      _ = 2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) := by
          field_simp [hj_pos.ne', hS₁_pos.ne']
          ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h_card_nat : K_min.card ≤ x / (u * y₂) := by
      have h1 : K_min.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact h1.trans (min_le_right _ _)
    have h_card_real : (K_min.card : ℝ) ≤ (x : ℝ) / ((u : ℝ) * (y₂ : ℝ)) := by
      have h1 : (K_min.card : ℝ) ≤ ((x / (u * y₂) : ℕ) : ℝ) := by exact_mod_cast h_card_nat
      have h2 : ((x / (u * y₂) : ℕ) : ℝ) ≤ (x : ℝ) / ((u * y₂ : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h2
      exact h1.trans h2
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((x : ℝ) / ((u : ℝ) * (y₂ : ℝ))) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (y₂ : ℝ)) := by ring

/-- Auxiliary `y₂`-Denominator Active-Window `u`-Summed Harmonic-Cancellation Theorem for
`roughCofactorShiftedPrimes`:
uses `min (x / w) (x / 2 ^ a₂) ≤ 2 ^ (min b (2 * m + 1 - a₂)) ≤ 2 ^ (a₂ / 9)` for `hK_le_M`
and `K ≤ x / (u * 2 ^ a₂)` for `K_min.card`, eliminating BOTH `3 ^ (36 * (l₁ + 1))` AND
`9 * b ≤ 2 * m + 1`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_aux
    {m a₁ a₂ b M₁_b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (h_min_le : min b (2 * m + 1 - a₂) ≤ a₂ / 9)
    (hP₁_b_le :
      let P₁_b := ∏ q ∈ primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁), q
      ((P₁_b : ℝ) / (P₁_b.totient : ℝ)) ≤ (M₁_b : ℝ))
    (h_quad : 12582912 * (m + 1) * M₁_b ≤ a₂ / 9 + 2)
    (h_tail : 48 * (m + 1) * M₁_b ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ a₁))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ a₁)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let S₁_b := primesUpTo (2 ^ b) \ primesUpTo (2 ^ a₁)
  let U_sdiff := (Finset.Icc 1 (2 ^ b)).filter (fun u => u.primeFactors ⊆ S₁_b)
  let P₁_b := ∏ q ∈ S₁_b, q
  let j := a₂ / 9
  let M := 2 ^ j
  let z := 2 ^ (2 * j)
  dsimp at hP₁_b_le
  have hy₁₂ : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) ha₁₂
  have hjy₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.div_le_self a₂ 9)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have h2x : 2 * x = 2 ^ (2 * m + 2) := by
    dsimp [x]
    rw [← _root_.pow_succ']
  have h_tree :=
    sum_roughMultiplierSieveSet_zero_le_card_roughCofactorShiftedPrimes_add_sum_U
      (x := x) (w := w) ha₁ ha₁₂ hw_pos hxz
  dsimp at h_tree
  rw [h2x] at h_tree
  have h_base := chebyshev_sum_roughMultiplierSieveSet_zero_ge hm ha₁
  rw [mul_one] at h_base
  have hx_pos : (0 : ℝ) < (x : ℝ) := by dsimp [x]; positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have ha₂_pos : (0 : ℝ) < ((2 ^ a₂ : ℕ) : ℝ) := by positivity
  have hUb_sub : U_b ⊆ U_sdiff := by
    intro u hu
    dsimp [U_b, U_sdiff, S₁_b] at hu ⊢
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    refine ⟨hu.1, Finset.subset_sdiff.mpr ⟨?_, hu.2.1⟩⟩
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu : p ≤ u := Nat.le_of_dvd hu.1.1 (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, hpu.trans hu.1.2⟩, hp_prime⟩
  have hP₁_b_pos : 0 < P₁_b :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hP₁_b_pf : P₁_b.primeFactors = S₁_b :=
    Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_primeFactors_subset_inv_le_div_totient
      (2 ^ b) S₁_b hP₁_b_pos (le_of_eq hP₁_b_pf.symm)).trans hP₁_b_le
  have h_sum_u :
      (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) ≤ 256 * (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hUb_sub (fun _ _ _ => by positivity)).trans ?_
    exact (sum_Icc_filter_smooth_div_totient_sq_le_mul_div_totient
      (2 ^ b) S₁_b hP₁_b_pos (le_of_eq hP₁_b_pf.symm)).trans
      (mul_le_mul_of_nonneg_left hP₁_b_le (by positivity))
  have hK_le_M : min (x / w) (x / 2 ^ a₂) ≤ M := by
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
    have h_min_pow : min (x / w) (x / 2 ^ a₂) ≤ 2 ^ (min b (2 * m + 1 - a₂)) := by
      rcases le_total b (2 * m + 1 - a₂) with h_le | h_le
      · rw [min_eq_left h_le, ← h_xw]
        exact min_le_left _ _
      · rw [min_eq_right h_le]
        exact (min_le_right _ _).trans h_xa₂
    exact h_min_pow.trans (Nat.pow_le_pow_right (by decide) h_min_le)
  have h_rem_each :
      ∀ u ∈ U_b,
        (∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
          2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2) +
            2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    have h_min_u : min (x / (u * w)) (x / (u * 2 ^ a₂)) ≤ M := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu1) (by omega)
      have h_uy : x / (u * 2 ^ a₂) ≤ x / 2 ^ a₂ :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left (2 ^ a₂) hu1) Nat.one_le_two_pow
      exact (min_le_min h_uw h_uy).trans hK_le_M
    exact sum_roughMultiplierSieveSet_w_mul_le_y₂_harmonic_cancel_selberg
      hu1 hw_pos hy₁₂ hu_rough hjy₂ le_rfl hMz h_min_u
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        524288 * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₁_b : ℝ) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b, 2048 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) / ((j : ℝ) + 2)) =
          (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (2048 * (x : ℝ) / ((j : ℝ) + 2)) * (256 * (M₁_b : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 524288 * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) := by ring
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      524288 * (M₁_b : ℝ) * (x : ℝ) / ((j : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj_pos (by positivity)]
    have h_quad_real : 12582912 * ((m : ℝ) + 1) * (M₁_b : ℝ) ≤ (j : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₁_b : ℝ) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * M₁_b * z ^ 4 ≤ 2 ^ a₂ := by
      calc
        48 * (m + 1) * M₁_b * z ^ 4
          ≤ 2 ^ (a₂ / 9) * (2 ^ (2 * (a₂ / 9))) ^ 4 :=
            Nat.mul_le_mul_right _ h_tail
        _ = 2 ^ (9 * (a₂ / 9)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
        _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a₂ 9)
    have h_pow_real :
        48 * ((m : ℝ) + 1) * (M₁_b : ℝ) * (z : ℝ) ^ 4 ≤ ((2 ^ a₂ : ℕ) : ℝ) := by
      exact_mod_cast h_pow_nat
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (M₁_b : ℝ) =
          (2 * (M₁_b : ℝ) * (z : ℝ) ^ 4 * (x : ℝ)) / ((2 ^ a₂ : ℕ) : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_pow_real hx_pos.le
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
          (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) := by
    exact_mod_cast h_base
  have h_tree_real :
      (∑ k ∈ K, ((roughMultiplierSieveSet x 0 (2 ^ a₁) (k * 1)).card : ℝ)) ≤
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

/-- Closed-Form `y₂`-Denominator Active-Window Harmonic-Cancellation Theorem for
`roughCofactorShiftedPrimes`:
eliminates `3 ^ (36 * (l₁ + 1))`, `l₁`, `9 * b ≤ 2 * m + 1`, `b ≤ 2 ^ a₁`, `b + 1`, `4 ^ t`,
`(18 * d + 1) ^ t`, `t`, `d`, `U_sum`, `L`, `M`, and `z` simultaneously! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed
    {m a₁ a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (h_min_le : min b (2 * m + 1 - a₂) ≤ a₂ / 9)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  have h_win' : 36 * (b - a₁) ≤ 1 * (a₁ + 2) := by linarith
  have hP₁_b := div_totient_prod_sdiff_primesUpTo_two_pow_le ha₁_b h_win'
  rw [pow_one] at hP₁_b
  have h_quad' : 12582912 * (m + 1) * 3 ≤ a₂ / 9 + 2 := by linarith
  have h_tail' : 48 * (m + 1) * 3 ≤ 2 ^ (a₂ / 9) := by linarith
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_aux
    hm ha₁ ha₁₂ hb_le h_min_le hP₁_b h_quad' h_tail'

/-- Closed-Form `y₂`-Denominator Active-Window Harmonic-Cancellation Theorem for
`smoothShiftedPrimes`:
eliminates `3 ^ (36 * (l₁ + 1))`, `l₁`, `9 * b ≤ 2 * m + 1`, `b ≤ 2 ^ a₁`, `b + 1`, `4 ^ t`,
`(18 * d + 1) ^ t`, `t`, `d`, `U_sum`, `L`, `M`, and `z` simultaneously! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed
    {m a₁ a₂ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₁_b : a₁ ≤ 2 * m + 1 - a₂) (ha₁₂ : a₁ ≤ a₂)
    (h_min_le : 2 * m + 1 - a₂ ≤ a₂ / 9)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_min_eq : min (2 * m + 1 - a₂) (2 * m + 1 - a₂) ≤ a₂ / 9 := by
    rw [min_self]
    exact h_min_le
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed
      hm ha₁ ha₁_b ha₁₂ hb_le h_min_eq h_win h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_active_y₂_harmonic_cancel_closed
    {m a₁ a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂) (ha₁_b : a₁ ≤ b) (ha₁₂ : a₁ ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_min_le : min b (2 * m + 1 - a₂) ≤ a₂ / 9)
    (h_win : 36 * (b - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) *
        ((((12 * 2 ^ (2 * m + 1 - b)) / (a₂ + 2)) + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤
          2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed
      hm ha₁ ha₁_b ha₁₂ hb_le h_min_le h_win h_quad h_tail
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
`smoothShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_active_y₂_harmonic_cancel_closed
    {m a₁ a₂ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₁ : 1 ≤ a₁) (ha₂_ge5 : 5 ≤ a₂)
    (ha₁_b : a₁ ≤ 2 * m + 1 - a₂) (ha₁₂ : a₁ ≤ a₂)
    (h_min_le : 2 * m + 1 - a₂ ≤ a₂ / 9)
    (h_win : 36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2)
    (h_quad : 37748736 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 144 * (m + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_active_y₂_harmonic_cancel_closed
      hm ha₁ ha₁_b ha₁₂ h_min_le h_win h_quad h_tail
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

/-- Direct `a₁ = 1` Smooth-Harmonic-Cancellation Selberg Bound at node `u`:
bounds `∑ k ∈ K_min, k / φ(k)^2 ≤ 512` unconditionally at `a₁ = 1` (via `P₁ = 2, φ(P₁) = 1`,
requiring NO `K ≤ M` hypothesis!), while splitting `(∑ m ∈ S₂(M), 1 / m)^2` into one copy
`≥ (j + 2) / 2` (for `2 ^ j ≤ M`, `2 ^ j ≤ y₂`) and one copy `≥ ∑ u' ∈ U_b, 1 / u'`
(for `2 ^ b ≤ M`), which cancels `∑ u ∈ U_b, u / φ(u)^2 ≤ 256 * ∑ u' ∈ U_b, 1 / u'`
IDENTICALLY without any sub-critical window `36 * (b - a₁) ≤ a₁ + 2`, without `3 ^ (36 * (l₁ + 1))`,
and without `(b + 1)` in `h_quad`! -/
theorem sum_roughMultiplierSieveSet_w_mul_le_one_direct_cancel_selberg
    {x w y₂ b u j M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ 1)))
    (hjy₂ : 2 ^ j ≤ y₂) (hjM : 2 ^ j ≤ M) (hbM : 2 ^ b ≤ M) (hMz : M * M ≤ z) :
    let U_b := (Finset.Icc (1 : ℕ) (2 ^ b)).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ 1)) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1)),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
        (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) +
        2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (y₂ : ℝ)) := by
  intro U_b
  have hy₂_pos : 1 ≤ y₂ := Nat.one_le_two_pow.trans hjy₂
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow.trans hjM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let P₁ := ∏ q ∈ primesUpTo (2 ^ 1), q
  have hP₁_le : ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ ((2 : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_le_two
  have h_eq_nat :=
    sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := 2 ^ 1) hu hw hy₂_pos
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
    have h_card_nat : K_min.card ≤ x / (u * y₂) := by
      have h1 : K_min.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact h1.trans (min_le_right _ _)
    have h_card_real : (K_min.card : ℝ) ≤ (x : ℝ) / ((u : ℝ) * (y₂ : ℝ)) := by
      have h1 : (K_min.card : ℝ) ≤ ((x / (u * y₂) : ℕ) : ℝ) := by exact_mod_cast h_card_nat
      have h2 : ((x / (u * y₂) : ℕ) : ℝ) ≤ (x : ℝ) / ((u * y₂ : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h2
      exact h1.trans h2
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((x : ℝ) / ((u : ℝ) * (y₂ : ℝ))) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * (y₂ : ℝ)) := by ring

/-- Auxiliary Direct `a₁ = 1` Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
eliminates `a₁`, `l₁`, `3 ^ (36 * (l₁ + 1))`, `36 * (b - a₁) ≤ a₁ + 2`, `b ≤ 2 ^ a₁`,
`4 ^ t`, `(18 * d + 1) ^ t`, `t`, `d`, `U_sum`, `L`, and `(b + 1)` in `h_quad` simultaneously! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_aux
    {m a₂ b j M z : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hja₂ : j ≤ a₂) (hjM : 2 ^ j ≤ M) (hbM : 2 ^ b ≤ M) (hMz : M * M ≤ z)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ a₂) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ 1)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  have hjy₂ : 2 ^ j ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) hja₂
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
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
  have ha₂_pos : (0 : ℝ) < ((2 ^ a₂ : ℕ) : ℝ) := by positivity
  have h1_mem_Ub : 1 ∈ U_b := by
    dsimp [U_b]
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Nat.one_le_two_pow⟩, by simp, by simp⟩
  have hUb_pos : 0 < ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ) := by
    have h_le := Finset.single_le_sum
      (f := fun u' : ℕ => (1 : ℝ) / (u' : ℝ))
      (fun _ _ => by positivity) h1_mem_Ub
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by simp]
  have h_Ub_inv_le : (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) ≤ (b : ℝ) + 1 := by
    have h_sub_icc : U_b ⊆ Finset.Icc 1 (2 ^ b) := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg h_sub_icc (fun _ _ _ => by positivity)).trans
      (sum_Icc_two_pow_inv_le b)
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
            2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    exact sum_roughMultiplierSieveSet_w_mul_le_one_direct_cancel_selberg
      hu1 hw_pos hu_rough hjy₂ hjM hbM hMz
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * (x : ℝ) / ((j : ℝ) + 2) +
          (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * ((b : ℝ) + 1) := by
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
    · have h_err_factor :
          (∑ u ∈ U_b, 2 * (x : ℝ) * (z : ℝ) ^ 4 / ((u : ℝ) * ((2 ^ a₂ : ℕ) : ℝ))) =
            (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * (∑ u ∈ U_b, (1 : ℝ) / (u : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_err_factor]
      exact mul_le_mul_of_nonneg_left h_Ub_inv_le (by positivity)
  have h_main :
      1048576 * (x : ℝ) / ((j : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hj_pos (by positivity)]
    have h_quad_real : 25165824 * ((m : ℝ) + 1) ≤ (j : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * ((b : ℝ) + 1) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_tail_real :
        48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * (z : ℝ) ^ 4 ≤ ((2 ^ a₂ : ℕ) : ℝ) := by
      exact_mod_cast h_tail
    have h_lhs_eq :
        (2 * (x : ℝ) * (z : ℝ) ^ 4 / ((2 ^ a₂ : ℕ) : ℝ)) * ((b : ℝ) + 1) =
          (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 * (x : ℝ)) / ((2 ^ a₂ : ℕ) : ℝ) := by ring
    rw [h_lhs_eq, div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_mul := mul_le_mul_of_nonneg_right h_tail_real hx_pos.le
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

/-- Closed-Form Direct `a₁ = 1` Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
eliminates `a₁`, `l₁`, `3 ^ (36 * (l₁ + 1))`, `36 * (b - a₁) ≤ a₁ + 2`, `b ≤ 2 ^ a₁`,
`4 ^ t`, `(18 * d + 1) ^ t`, `t`, `d`, `U_sum`, `L`, `M`, `z`, and `(b + 1)` in `h_quad`
simultaneously! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed
    {m a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1)
    (hba₂ : b ≤ a₂ / 9)
    (h_quad : 25165824 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let j := a₂ / 9
  let M := 2 ^ j
  let z := 2 ^ (2 * j)
  have hja₂ : j ≤ a₂ := Nat.div_le_self a₂ 9
  have hbM : 2 ^ b ≤ M := Nat.pow_le_pow_right (by decide) hba₂
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have h_tail' : 48 * (m + 1) * (b + 1) * z ^ 4 ≤ 2 ^ a₂ := by
    calc
      48 * (m + 1) * (b + 1) * z ^ 4
        ≤ 2 ^ (a₂ / 9) * (2 ^ (2 * (a₂ / 9))) ^ 4 :=
          Nat.mul_le_mul_right _ h_tail
      _ = 2 ^ (9 * (a₂ / 9)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
      _ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a₂ 9)
  exact roughCofactorShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_aux
    hm ha₂ hb_le hja₂ le_rfl hbM hMz h_quad h_tail'

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_one_direct_cancel_closed
    {m a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hb_le : b ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (hba₂ : b ≤ a₂ / 9)
    (h_quad : 25165824 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (a₂ / 9))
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
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed
      hm ha₂ hb_le hba₂ h_quad h_tail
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

/-- Closed-Form Direct `a₁ = 1` Harmonic-Cancellation Theorem for `smoothShiftedPrimes`:
eliminates `a₁`, `l₁`, `3 ^ (36 * (l₁ + 1))`, `36 * (2 * m + 1 - a₂ - a₁) ≤ a₁ + 2`,
`4 ^ t`, `(18 * d + 1) ^ t`, `t`, `d`, `U_sum`, `L`, `M`, `z`, and `(2 * m + 1 - a₂ + 1)`
in `h_quad` simultaneously! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed
    {m a₂ : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hba₂ : 2 * m + 1 - a₂ ≤ a₂ / 9)
    (h_quad : 25165824 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (a₂ / 9)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have hb_le : 2 * m + 1 - a₂ ≤ 2 * m + 1 := Nat.sub_le _ _
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed
      hm ha₂ hb_le hba₂ h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`smoothShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_one_direct_cancel_closed
    {m a₂ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hba₂ : 2 * m + 1 - a₂ ≤ a₂ / 9)
    (h_quad : 25165824 * (m + 1) ≤ a₂ / 9 + 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (a₂ / 9))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_one_direct_cancel_closed
      hm ha₂ hba₂ h_quad h_tail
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

/-- Smooth-Count (`K_min.card ≤ b + 1` via `card_Icc_filter_smooth_le_pow` at `a₁ = 1`!)
Direct Smooth-Harmonic-Cancellation Selberg Bound at node `u`:
since `primesUpTo (2 ^ 1) = {2}` has cardinality `1`, the number of `2`-smooth multipliers
`k ∈ [1, K]` with `K ≤ x / w ≤ 2 ^ b` is at most `(b + 1) ^ 1 = b + 1` (eliminating `x` from the
numerator of the Selberg error term and allowing `j = a₂`, `M = 2 ^ a₂`, `z = 2 ^ (2 * a₂)`!) -/
theorem sum_roughMultiplierSieveSet_w_mul_le_one_smooth_count_direct_cancel_selberg
    {x w y₂ b u j M z : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w) (hxb : x / w ≤ 2 ^ b)
    (hu_rough : Disjoint u.primeFactors (primesUpTo (2 ^ 1)))
    (hjy₂ : 2 ^ j ≤ y₂) (hjM : 2 ^ j ≤ M) (hbM : 2 ^ b ≤ M) (hMz : M * M ≤ z) :
    let U_b := (Finset.Icc (1 : ℕ) (2 ^ b)).filter
      (fun u' => Disjoint u'.primeFactors (primesUpTo (2 ^ 1)) ∧ u'.primeFactors ⊆ primesUpTo y₂)
    (∑ k ∈ (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1)),
      ((roughMultiplierSieveSet x w y₂ (k * u)).card : ℝ)) ≤
      4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
        (((j : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) +
        2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 := by
  intro U_b
  have hy₂_pos : 1 ≤ y₂ := Nat.one_le_two_pow.trans hjy₂
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow.trans hjM
  let K := min (x / (u * w)) (x / (u * y₂))
  let K_min := (Finset.Icc 1 K).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let S₂ := (Finset.Icc 1 M).filter (fun m => m.primeFactors ⊆ primesUpTo y₂)
  let P₁ := ∏ q ∈ primesUpTo (2 ^ 1), q
  have hP₁_le : ((P₁ : ℝ) / (P₁.totient : ℝ)) ≤ ((2 : ℕ) : ℝ) :=
    div_totient_prod_primesUpTo_two_le_two
  have h_eq_nat :=
    sum_roughMultiplierSieveSet_w_eq_sum_min_div (x := x) (y₁ := 2 ^ 1) hu hw hy₂_pos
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
    have hKb : K ≤ 2 ^ b := by
      have h_uw : x / (u * w) ≤ x / w :=
        Nat.div_le_div_left (Nat.le_mul_of_pos_left w hu) (by omega)
      exact (min_le_left _ _).trans (h_uw.trans hxb)
    have h_card_nat : K_min.card ≤ b + 1 := by
      have h_pow := card_Icc_filter_smooth_le_pow (P := primesUpTo (2 ^ 1)) hKb
      have hP_card : (primesUpTo 2).card = 1 := by decide
      simpa [K_min, hP_card] using h_pow
    have h_card_real : (K_min.card : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast h_card_nat
    calc
      (K_min.card : ℝ) * (2 * (z : ℝ) ^ 4)
        ≤ ((b : ℝ) + 1) * (2 * (z : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h_card_real (by positivity)
      _ = 2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 := by ring

/-- Closed-Form Smooth-Count (`j = a₂`, `M = 2 ^ a₂`, `z = 2 ^ (2 * a₂)`) Direct `a₁ = 1`
Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
because `K_min.card ≤ b + 1` eliminates `x = 2 ^ (2 * m + 1)` from the numerator of the Selberg
error term, `z ^ 4 = 2 ^ (8 * a₂)` is compared against `2 ^ (2 * m + 1)` instead of `2 ^ a₂`,
allowing `j = a₂` (`25165824 * (m + 1) ≤ a₂ + 2`) whenever `b ≤ a₂` and `b + 8 * a₂ ≤ 2 * m + 1`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed
    {m a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hba₂ : b ≤ a₂) (hba₂_le : b + 8 * a₂ ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * a₂)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ 1)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let M := 2 ^ a₂
  let z := 2 ^ (2 * a₂)
  have hb_le : b ≤ 2 * m + 1 := by omega
  have hbM : 2 ^ b ≤ M := Nat.pow_le_pow_right (by decide) hba₂
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have hxb : x / w ≤ 2 ^ b := by
    dsimp [x, w]
    rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
    exact le_of_eq (by congr 1; omega)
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
  have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) + 2 := by positivity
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
            (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) +
            2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    exact sum_roughMultiplierSieveSet_w_mul_le_one_smooth_count_direct_cancel_selberg
      hu1 hw_pos hxb hu_rough le_rfl le_rfl hbM hMz
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * (x : ℝ) / ((a₂ : ℝ) + 2) +
          ((2 ^ b : ℕ) : ℝ) * (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b,
            4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
              (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) =
          (4096 * (x : ℝ) / (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum (f := fun u : ℕ => (u : ℝ) / (u.totient : ℝ) ^ 2)]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * (x : ℝ) / (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * (x : ℝ) / (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
              (256 * ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * (x : ℝ) / ((a₂ : ℝ) + 2) := by
            field_simp [ha₂_pos.ne', hUb_pos.ne']
            ring
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hUb_card_real (by positivity)
  have h_main :
      1048576 * (x : ℝ) / ((a₂ : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_quad_real : 25165824 * ((m : ℝ) + 1) ≤ (a₂ : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      ((2 ^ b : ℕ) : ℝ) * (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * (b + 1) * 2 ^ b * z ^ 4 ≤ x := by
      calc
        48 * (m + 1) * (b + 1) * 2 ^ b * z ^ 4
          ≤ 2 ^ (2 * m + 1 - b - 8 * a₂) * 2 ^ b * (2 ^ (2 * a₂)) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_tail)
        _ = 2 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
    have h_pow_real :
        48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * ((2 ^ b : ℕ) : ℝ) * (z : ℝ) ^ 4 ≤ (x : ℝ) := by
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

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_one_smooth_count_direct_cancel_closed
    {m a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hba₂ : b ≤ a₂) (hba₂_le : b + 8 * a₂ ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * a₂))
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
  have ha₂_w : a₂ ≤ 2 * m + 1 - b := by omega
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed
      hm ha₂ hba₂ hba₂_le h_quad h_tail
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

/-- Closed-Form Smooth-Count (`j = a₂`, `M = 2 ^ a₂`, `z = 2 ^ (2 * a₂)`) Direct `a₁ = 1`
Harmonic-Cancellation Theorem for `smoothShiftedPrimes`:
requires only `2 * m + 1 - a₂ ≤ a₂` and `25165824 * (m + 1) ≤ a₂ + 2` (improving `a₂ / 9` to `a₂`!) -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed
    {m a₂ : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hba₂ : 2 * m + 1 - a₂ ≤ a₂) (hba₂_le : (2 * m + 1 - a₂) + 8 * a₂ ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂) - 8 * a₂)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed
      hm ha₂ hba₂ hba₂_le h_quad h_tail
  have h_sub_le : 2 * m + 1 - (2 * m + 1 - a₂) ≤ a₂ := by omega
  have h_pow_le : 2 ^ (2 * m + 1 - (2 * m + 1 - a₂)) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) h_sub_le
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`smoothShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_one_smooth_count_direct_cancel_closed
    {m a₂ m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hba₂ : 2 * m + 1 - a₂ ≤ a₂) (hba₂_le : (2 * m + 1 - a₂) + 8 * a₂ ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * (2 * m + 1 - a₂ + 1) ≤ 2 ^ (2 * m + 1 - (2 * m + 1 - a₂) - 8 * a₂))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_one_smooth_count_direct_cancel_closed
      hm ha₂ hba₂ hba₂_le h_quad h_tail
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

/-- Unconstrained-`b` (`M = 2 ^ (max b a₂)`, `z = 2 ^ (2 * max b a₂)`) Smooth-Count Direct `a₁ = 1`
Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
eliminates `b ≤ a₂` while keeping `25165824 * (m + 1) ≤ a₂ + 2`! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_smooth_count_direct_cancel_closed
    {m a₂ b : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂)
    (hba₂_le : b + 8 * max b a₂ ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b a₂)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
  let K := (Finset.Icc 1 x).filter (fun k => k.primeFactors ⊆ primesUpTo (2 ^ 1))
  let U_b := (Finset.Icc 1 (2 ^ b)).filter
    (fun u => Disjoint u.primeFactors (primesUpTo (2 ^ 1)) ∧ u.primeFactors ⊆ primesUpTo (2 ^ a₂))
  let M := 2 ^ (max b a₂)
  let z := 2 ^ (2 * max b a₂)
  have hb_le : b ≤ 2 * m + 1 := by omega
  have hjM : 2 ^ a₂ ≤ M := Nat.pow_le_pow_right (by decide) (le_max_right b a₂)
  have hbM : 2 ^ b ≤ M := Nat.pow_le_pow_right (by decide) (le_max_left b a₂)
  have hMz : M * M ≤ z := by
    dsimp [M, z]
    rw [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have hw_pos : 1 ≤ w := Nat.one_le_two_pow
  have hxz : x / 2 ^ b ≤ w := le_of_eq (Nat.pow_div hb_le (by decide))
  have hxb : x / w ≤ 2 ^ b := by
    dsimp [x, w]
    rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
    exact le_of_eq (by congr 1; omega)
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
  have ha₂_pos : (0 : ℝ) < (a₂ : ℝ) + 2 := by positivity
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
            (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ))) +
            2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    exact sum_roughMultiplierSieveSet_w_mul_le_one_smooth_count_direct_cancel_selberg
      hu1 hw_pos hxb hu_rough le_rfl hjM hbM hMz
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * (x : ℝ) / ((a₂ : ℝ) + 2) +
          ((2 ^ b : ℕ) : ℝ) * (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4) := by
    refine (Finset.sum_le_sum h_rem_each).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h_factor :
          (∑ u ∈ U_b,
            4096 * ((u : ℝ) / (u.totient : ℝ) ^ 2) * (x : ℝ) /
              (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) =
          (4096 * (x : ℝ) / (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2) := by
        rw [Finset.mul_sum (f := fun u : ℕ => (u : ℝ) / (u.totient : ℝ) ^ 2)]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h_factor]
      calc
        (4096 * (x : ℝ) / (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
            (∑ u ∈ U_b, (u : ℝ) / (u.totient : ℝ) ^ 2)
          ≤ (4096 * (x : ℝ) / (((a₂ : ℝ) + 2) * (∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)))) *
              (256 * ∑ u' ∈ U_b, (1 : ℝ) / (u' : ℝ)) :=
            mul_le_mul_of_nonneg_left h_sum_u (by positivity)
        _ = 1048576 * (x : ℝ) / ((a₂ : ℝ) + 2) := by
            field_simp [ha₂_pos.ne', hUb_pos.ne']
            ring
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hUb_card_real (by positivity)
  have h_main :
      1048576 * (x : ℝ) / ((a₂ : ℝ) + 2) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ ha₂_pos (by positivity)]
    have h_quad_real : 25165824 * ((m : ℝ) + 1) ≤ (a₂ : ℝ) + 2 := by
      exact_mod_cast h_quad
    have h_mul := mul_le_mul_of_nonneg_right h_quad_real hx_pos.le
    linarith
  have h_err :
      ((2 ^ b : ℕ) : ℝ) * (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * (b + 1) * 2 ^ b * z ^ 4 ≤ x := by
      calc
        48 * (m + 1) * (b + 1) * 2 ^ b * z ^ 4
          ≤ 2 ^ (2 * m + 1 - b - 8 * max b a₂) * 2 ^ b * (2 ^ (2 * max b a₂)) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_tail)
        _ = 2 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
    have h_pow_real :
        48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * ((2 ^ b : ℕ) : ℝ) * (z : ℝ) ^ 4 ≤ (x : ℝ) := by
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

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_one_max_smooth_count_direct_cancel_closed
    {m a₂ b m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂)
    (hba₂_le : b + 8 * max b a₂ ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ a₂ + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b a₂))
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
  have ha₂_max : a₂ ≤ max b a₂ := le_max_right b a₂
  have ha₂_w : a₂ ≤ 2 * m + 1 - b := by omega
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_smooth_count_direct_cancel_closed
      hm ha₂ hba₂_le h_quad h_tail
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

/-- `a₂`-Decoupled (`M = 2 ^ (max b j)`, `z = 2 ^ (2 * max b j)` for arbitrary `j ≤ a₂`)
Smooth-Count Direct `a₁ = 1` Harmonic-Cancellation Theorem for `roughCofactorShiftedPrimes`:
completely decouples `a₂` from `z ^ 4 = 2 ^ (8 * max b j)` and decouples `b` from
`25165824 * (m + 1) ≤ j + 2`, eliminating `a₁`, `l₁`, `3 ^ (36 * (l₁ + 1))`,
`36 * (b - a₁) ≤ a₁ + 2`, `b ≤ 2 ^ a₁`, `8 * a₂ ≤ 2 * m + 1`, and `(b + 1)` in `h_quad`
simultaneously! -/
theorem roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed
    {m a₂ b j : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (roughCofactorShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 1 - b)) (2 ^ (2 * m + 2))).card := by
  let x := 2 ^ (2 * m + 1)
  let w := 2 ^ (2 * m + 1 - b)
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
  have hxb : x / w ≤ 2 ^ b := by
    dsimp [x, w]
    rw [Nat.pow_div (Nat.sub_le _ _) (by decide)]
    exact le_of_eq (by congr 1; omega)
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
            2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hu_rough, _⟩
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_icc).1
    exact sum_roughMultiplierSieveSet_w_mul_le_one_smooth_count_direct_cancel_selberg
      hu1 hw_pos hxb hu_rough hjy₂ hjM hbM hMz
  have h_sum_rem :
      (∑ u ∈ U_b, ∑ k ∈ K, ((roughMultiplierSieveSet x w (2 ^ a₂) (k * u)).card : ℝ)) ≤
        1048576 * (x : ℝ) / ((j : ℝ) + 2) +
          ((2 ^ b : ℕ) : ℝ) * (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4) := by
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
      ((2 ^ b : ℕ) : ℝ) * (2 * ((b : ℝ) + 1) * (z : ℝ) ^ 4) ≤
        (x : ℝ) / (24 * ((m : ℝ) + 1)) := by
    have h_pow_nat : 48 * (m + 1) * (b + 1) * 2 ^ b * z ^ 4 ≤ x := by
      calc
        48 * (m + 1) * (b + 1) * 2 ^ b * z ^ 4
          ≤ 2 ^ (2 * m + 1 - b - 8 * max b j) * 2 ^ b * (2 ^ (2 * max b j)) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_tail)
        _ = 2 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
    have h_pow_real :
        48 * ((m : ℝ) + 1) * ((b : ℝ) + 1) * ((2 ^ b : ℕ) : ℝ) * (z : ℝ) ^ 4 ≤ (x : ℝ) := by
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

/-- `a₂`-Decoupled (`M = 2 ^ (max b j)`, `z = 2 ^ (2 * max b j)`) Smooth-Count Direct `a₁ = 1`
Harmonic-Cancellation Theorem for `smoothShiftedPrimes`:
eliminates `a₁`, `l₁`, `3 ^ (36 * (l₁ + 1))`, `36 * (b - a₁) ≤ a₁ + 2`, `b ≤ 2 ^ a₁`,
`8 * a₂ ≤ 2 * m + 1`, and `(b + 1)` in `h_quad` simultaneously! -/
theorem smoothShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed
    {m a₂ b j : ℕ}
    (hm : 6 ≤ m) (ha₂ : 1 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_ge : 2 * m + 1 - b ≤ a₂)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j)) :
    2 ^ (2 * m + 1) ≤
      12 * (m + 1) *
        (smoothShiftedPrimes (2 ^ a₂) (2 ^ (2 * m + 2))).card := by
  have h_rc :=
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed
      hm ha₂ hja₂ hbj_le h_quad h_tail
  have h_pow_le : 2 ^ (2 * m + 1 - b) ≤ 2 ^ a₂ :=
    Nat.pow_le_pow_right (by decide) ha₂_ge
  have h_le_smooth :=
    card_roughCofactorShiftedPrimes_le_smoothShiftedPrimes_of_le
      (x := 2 ^ (2 * m + 2)) Nat.one_le_two_pow h_pow_le
  exact h_rc.trans (Nat.mul_le_mul_left _ h_le_smooth)

/-- Direct totient-fiber lower bound from
`roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_u_summed_one_max_j_smooth_count_direct_cancel_closed
    {m a₂ b j m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_w : a₂ ≤ 2 * m + 1 - b)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j))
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
    roughCofactorShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed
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
`smoothShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed`! -/
theorem exists_totient_fiber_gt_of_smooth_u_summed_one_max_j_smooth_count_direct_cancel_closed
    {m a₂ b j m₀ : ℕ}
    (hm : 6 ≤ m) (ha₂_ge5 : 5 ≤ a₂) (hja₂ : j ≤ a₂)
    (hbj_le : b + 8 * max b j ≤ 2 * m + 1) (ha₂_ge : 2 * m + 1 - b ≤ a₂)
    (h_quad : 25165824 * (m + 1) ≤ j + 2)
    (h_tail : 48 * (m + 1) * (b + 1) ≤ 2 ^ (2 * m + 1 - b - 8 * max b j))
    (h_pigeonhole :
      let k := (18 * 2 ^ a₂) / (a₂ + 2)
      12 * (m + 1) * ((1 + k) * (3 * (2 * m + 3) * m₀ + 1)) ≤ 2 ^ (2 * m + 1)) :
    let k := (18 * 2 ^ a₂) / (a₂ + 2)
    ∃ n : ℕ, 2 ^ k ≤ n ∧ n ≤ 2 ^ ((2 * m + 2) * k) ∧
      m₀ ^ k < { m' : ℕ | m'.totient = n }.ncard := by
  intro k
  have ha₂ : 1 ≤ a₂ := by omega
  have h_sm :=
    smoothShiftedPrimes_card_ge_of_u_summed_one_max_j_smooth_count_direct_cancel_closed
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


