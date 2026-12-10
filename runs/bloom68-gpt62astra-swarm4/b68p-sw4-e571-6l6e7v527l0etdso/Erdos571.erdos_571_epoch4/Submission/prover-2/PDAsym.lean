import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Degree control from a finite shadow estimate -/

namespace Erdos571

open SimpleGraph Filter
open scoped Asymptotics

variable {V : Type*}

/-- An asymptotic extremal estimate with a nonnegative power can be used on a
graph of *any* order, in particular on a possibly empty or small link. -/
private lemma pd_global_extremal_power_bound (F : SimpleGraph V) {p : ℝ} (hp : 0 ≤ p)
    (hb : (fun n : ℕ ↦ (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ p := by
  obtain ⟨c, hc, hc'⟩ := Asymptotics.isBigO_iff'.mp hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc'
  let C := max c (N.choose 2 : ℝ)
  have hC : 0 ≤ C := hc.le.trans (le_max_left ..)
  have htriv (n : ℕ) : extremalNumber n F ≤ n.choose 2 := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ _; exact card_edgeFinset_le_card_choose_two
  refine ⟨C, hC, fun n ↦ ?_⟩
  by_cases h : N ≤ n
  · have h' : (extremalNumber n F : ℝ) ≤ c * (n : ℝ)^p := by
      simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)]
        using hN n h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  by_cases hn : n = 0
  · subst n
    have hz : extremalNumber 0 F = 0 := Nat.le_zero.mp (by simpa using htriv 0)
    rw [hz, Nat.cast_zero]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc
    _ ≤ (N.choose 2 : ℝ) := by exact_mod_cast (htriv n).trans (Nat.choose_le_choose 2 (by omega : n ≤ N))
    _ ≤ C := le_max_right ..
    _ ≤ _ := le_mul_of_one_le_right hC (Real.one_le_rpow hn1 hp)

/-- A shadow of order at most `2 * K * d` contributes at most a constant times
`d ^ (1 + t)`. Cancelling this power in the finite estimate controls the degree
scale `d`, uniformly in the ambient order `n` and the shadow order `m`. -/
lemma degree_control_of_shadow (F : SimpleGraph V) (L K : ℕ) (hL : 0 < L)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hb : (fun n : ℕ ↦ (extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + t))) (Q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n d m : ℕ), m ≤ 2 * K * d →
      d ^ (L + 2) ≤ n * Q * extremalNumber m F →
      (d : ℝ) ≤ C * (n : ℝ) ^ (1 / ((L : ℝ) + 1 - t)) := by
  let p := 1 + t
  let s := (L : ℝ) + 1 - t
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hs : 0 < s := by
    have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    dsimp [s]; linarith
  have hsum : s + p = ((L + 2 : ℕ) : ℝ) := by dsimp [s, p]; push_cast; ring
  obtain ⟨B, hB, hbound⟩ := pd_global_extremal_power_bound F hp hb
  let A := (Q : ℝ) * B * (2 * (K : ℝ)) ^ p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A ^ (1 / s), Real.rpow_nonneg hA _, ?_⟩
  intro n d m hm hcount
  by_cases hd : d = 0
  · rw [hd, Nat.cast_zero]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hm' : (m : ℝ) ≤ 2 * (K : ℝ) * d := by exact_mod_cast hm
  have hshadow : (extremalNumber m F : ℝ) ≤ B * (2 * (K : ℝ) * d) ^ p :=
    (hbound m).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hm' hp) hB)
  have hpow : (d : ℝ) ^ s ≤ A * n := by
    apply le_of_mul_le_mul_right (a := (d : ℝ) ^ p) _ (Real.rpow_pos_of_pos hd' p)
    calc
      (d : ℝ) ^ s * (d : ℝ) ^ p = (d : ℝ) ^ (L + 2 : ℕ) := by
        rw [← Real.rpow_add hd', hsum, Real.rpow_natCast]
      _ ≤ (n : ℝ) * Q * (extremalNumber m F : ℝ) := by exact_mod_cast hcount
      _ ≤ (n : ℝ) * Q * (B * (2 * (K : ℝ) * d) ^ p) :=
        mul_le_mul_of_nonneg_left hshadow (by positivity)
      _ = A * n * (d : ℝ) ^ p := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) (Nat.cast_nonneg d)]
        dsimp only [A]; ring
  simpa only [one_div, Real.mul_rpow hA (Nat.cast_nonneg n)] using
    (Real.le_rpow_inv_iff_of_pos hd'.le (mul_nonneg hA (Nat.cast_nonneg n)) hs).2 hpow

end Erdos571
