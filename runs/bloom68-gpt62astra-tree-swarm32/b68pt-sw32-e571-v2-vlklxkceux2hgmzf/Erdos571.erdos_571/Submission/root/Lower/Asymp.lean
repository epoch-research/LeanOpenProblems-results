import Mathlib

/-!
# Interpolating extremal lower bounds

The normalized extremal density is nonincreasing, so a lower bound on the
geometrically spaced sequence `2*(2^s)^b` extends to all sufficiently large
orders.  This also works if the forbidden graph has isolated vertices.
-/

namespace Erdos571.Lower

open Filter Asymptotics SimpleGraph

/-- When going down in the number of vertices by at most a constant factor,
only a constant factor of the extremal number is lost. -/
private lemma extremal_restrict {W : Type*} (H : SimpleGraph W) {n M k : ℕ}
    (hn : 2 ≤ n) (hnM : n ≤ M) (hMk : M ≤ k*n) :
    (extremalNumber M H : ℝ) ≤ 2 * (k : ℝ)^2 * (extremalNumber n H : ℝ) := by
  have h : (extremalNumber M H : ℝ) * n.choose 2 ≤ (extremalNumber n H : ℝ) * M.choose 2 :=
    (div_le_div_iff₀ (mod_cast Nat.choose_pos (hn.trans hnM)) (mod_cast Nat.choose_pos hn)).mp
      (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnM) hnM)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : (n : ℝ)^2 ≤ 4 * n.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hn')]
  have hMk' : (M : ℝ) ≤ (k : ℝ)*n := by exact_mod_cast hMk
  have hlarge : (M.choose 2 : ℝ) ≤ (k : ℝ)^2 * (n : ℝ)^2 / 2 := by
    rw [Nat.cast_choose_two]
    have hs : (M : ℝ)^2 ≤ ((k : ℝ)*n)^2 := pow_le_pow_left₀ (by positivity) hMk' 2
    nlinarith [show 0 ≤ (M : ℝ) by positivity]
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)^2 by positivity)
  calc
    (extremalNumber M H : ℝ) * (n : ℝ)^2 ≤ (extremalNumber M H : ℝ) * (4 * n.choose 2) := by gcongr
    _ = 4 * ((extremalNumber M H : ℝ) * n.choose 2) := by ring
    _ ≤ 4 * ((extremalNumber n H : ℝ) * M.choose 2) := by gcongr
    _ ≤ 4 * ((extremalNumber n H : ℝ) * ((k : ℝ)^2 * (n : ℝ)^2 / 2)) := by gcongr
    _ = (2 * (k : ℝ)^2 * (extremalNumber n H : ℝ)) * (n : ℝ)^2 := by ring

/-- A dyadic subsequence lower bound implies the claimed power-law `Ω`
estimate for every sufficiently large number of vertices. -/
theorem asymp_power_lower {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) {W : Type*}
    (H : SimpleGraph W)
    (h : ∀ᶠ s : ℕ in atTop, (2^(s*(2*b-a)) : ℕ) ≤ 2 * extremalNumber (2*(2^s)^b) H) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b)) =O[atTop] (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  let d : ℕ := 2^b
  have hd : 1 < d := one_lt_pow₀ (by decide) hb.ne'
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp h
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have ea : a ≤ 2*b := by omega
  have hp : 0 ≤ 2 - (a : ℝ)/b := sub_nonneg.mpr <| (div_le_iff₀ hb').2 (by exact_mod_cast ea)
  have he : (b : ℝ) * (2 - (a : ℝ)/b) = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub ea]
    push_cast
    field_simp
  apply IsBigO.of_bound (4 * ((2*d : ℕ) : ℝ)^2)
  rw [eventually_atTop]
  refine ⟨max 2 (d^s₀), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  let s := Nat.log d n + 1
  have hss : s₀ ≤ s := Nat.le_succ_of_le (Nat.le_log_of_pow_le hd ((le_max_right ..).trans hn))
  have hle : n ≤ d^s := (Nat.lt_pow_succ_log_self hd n).le
  have hge : d^s ≤ d*n := by
    dsimp [s]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self d (by omega))
  have heq : (2^s)^b = d^s := by
    dsimp [d]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm b s]
  let M := 2*(2^s)^b
  have hM : M ≤ (2*d)*n := by
    dsimp [M]; rw [heq, mul_assoc]
    exact Nat.mul_le_mul_left 2 hge
  have hnM : n ≤ M := hle.trans (by dsimp [M]; rw [heq]; omega)
  have h1 : (n : ℝ) ^ (2 - (a : ℝ)/b) ≤ (2^(s*(2*b-a)) : ℕ) := by
    calc
      _ ≤ (((2^s : ℕ) : ℝ)^b)^(2 - (a : ℝ)/b) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle.trans_eq heq.symm) hp
      _ = ((2^s : ℕ) : ℝ)^(2*b-a) := by
        rw [← Real.rpow_natCast_mul (by positivity), he, Real.rpow_natCast]
      _ = (2^(s*(2*b-a)) : ℕ) := by norm_cast; exact (pow_mul ..).symm
  have h2 : ((2^(s*(2*b-a)) : ℕ) : ℝ) ≤ 2 * (extremalNumber M H : ℝ) := by
    exact_mod_cast hs₀ s hss
  have h3 := extremal_restrict H hn2 hnM hM
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Nat.abs_cast]
  calc
    _ ≤ 2 * (extremalNumber M H : ℝ) := h1.trans h2
    _ ≤ 2 * (2 * ((2*d : ℕ) : ℝ)^2 * (extremalNumber n H : ℝ)) := by gcongr
    _ = _ := by ring

end Erdos571.Lower
