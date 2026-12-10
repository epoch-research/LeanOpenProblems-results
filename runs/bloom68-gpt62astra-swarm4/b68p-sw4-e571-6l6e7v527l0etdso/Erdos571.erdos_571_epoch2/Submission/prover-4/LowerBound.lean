import Submission.PowerLower

open SimpleGraph Filter Asymptotics
open Fintype (card)

namespace Erdos571.Lower

/-- Sampling down from `m` to `n` vertices loses at most a constant times the
square of the size ratio. This version works even for patterns with isolates. -/
theorem sample_down {U : Type} (G : SimpleGraph U) {n m C : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (hmC : m ≤ C*n) : (extremalNumber m G : ℝ) ≤ (2*(C : ℝ)^2) * (extremalNumber n G) := by
  have hm := hn.trans hnm
  have hd := antitoneOn_extremalNumber_div_choose_two G hn hm hnm
  have hp : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hp' : (0 : ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos hm
  change (_ : ℝ) / _ ≤ _ / _ at hd
  rw [div_le_div_iff₀ hp' hp] at hd
  apply le_of_mul_le_mul_right ?_ hp
  calc _ ≤ _ := hd
       _ ≤ (extremalNumber n G : ℝ) * ((2*(C : ℝ)^2) * (n.choose 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hc : (m : ℝ) ≤ C*n := by exact_mod_cast hmC
          have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
          rw [Nat.cast_choose_two, Nat.cast_choose_two]
          have h₂ : (m : ℝ)^2 ≤ (C*n : ℝ)^2 := by gcongr
          have h₃ : 0 ≤ (C : ℝ)^2 * (n : ℝ) * (n-2) := by positivity
          nlinarith
       _ = _ := by ring

private theorem interpolate_scales {U : Type} (G : SimpleGraph U) {a b p n₀ : ℕ}
    (hb : 0 < b) (ha : a ≤ b) (hp : 1 < p)
    (sc : ∀ k : ℕ, 0 < k → n₀ < p^k → (p^k)^(2*b-a) ≤ extremalNumber (2*(p^k)^b) G) :
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / b)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n G : ℝ)) := by
  let base := p^b
  have hb' : 1 < base := Nat.one_lt_pow hb.ne' hp
  let C := 2*base
  refine isBigO_iff.mpr ⟨2*(C : ℝ)^2, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (n₀^b)] with n hn hn₁
  let k := Nat.log base n + 1
  let q := p^k
  have hq : q^b = base^k := (pow_right_comm p k b)
  have hnq : n < q^b := hq ▸ Nat.lt_pow_succ_log_self hb' n
  have hq₀ : n₀ < q := by
    by_contra! h; exact hnq.not_ge ((Nat.pow_le_pow_left h b).trans hn₁)
  have hle : q^b ≤ base*n := by
    rw [hq, show k = _+1 by rfl, pow_succ', Nat.mul_le_mul_left_iff (by omega)]
    exact Nat.pow_log_le_self base (by omega)
  have hs := sample_down G hn (hnq.le.trans (by omega))
    (show 2*q^b ≤ C*n by dsimp [C]; rw [mul_assoc]; omega)
  have h : 0 ≤ 2 - (a : ℝ) / b := by
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have har : (a : ℝ) ≤ b := by exact_mod_cast ha
    linarith [div_le_one_of_le₀ har hbr.le]
  have hnorm : ‖(n : ℝ) ^ (2 - (a : ℝ) / b)‖ = (n : ℝ) ^ (2 - (a : ℝ) / b) :=
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [hnorm, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ ((q : ℝ)^b) ^ (2 - (a : ℝ) / b) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnq.le) h
    _ = ((q : ℝ)^(2*b-a)) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne']
    _ ≤ extremalNumber (2*q^b) G := by exact_mod_cast sc k (by dsimp [k]; omega) hq₀
    _ ≤ _ := hs

/-- The Bukh–Conlon lower bound for clean powers. No balancedness hypothesis is
needed for this one-sided statement. -/
theorem Pattern.power_lower {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    [Nonempty A] (D : Pattern R A B) (hab : card A ≤ card B) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - (card A : ℝ) / card B)) =O[atTop]
        (fun n : ℕ ↦ (extremalNumber n (D.power t) : ℝ)) := by
  obtain ⟨p,hp,t₀,n₀,h⟩ := D.scale_lower hab
  exact ⟨t₀, fun t ht ↦ interpolate_scales _ ((Fintype.card_pos (α := A)).trans_le hab) hab hp.one_lt (h t ht)⟩

end Erdos571.Lower
