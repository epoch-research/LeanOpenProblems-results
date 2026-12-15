import Submission.SiegPower
import Submission.SiegEuler

/-!
# Siegel's lower bound for real nonprincipal Dirichlet characters

Fix the exponent loss. Test the entire function `(s-1) ζ(s) L(s,χ)` just to the
left of 1. If its value there is nonnegative for every χ, quantitative Landau
(`SiegLandau`, `SiegPower`) suffices. Otherwise fix one offending character χ
and an intervening zero. For **every** other ψ we can now test the four-factor
product at this same zero. Its residue controls `L(1,ψ)` since `L(1,χψ)` costs
only a small power (`SiegL`). The case of principal χψ uses only comparison of
Euler factors (`SiegEuler`). The dependence on the chosen χ and zero is what
makes this proof ineffective. No primitivity is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Filter

/-- Siegel's lower bound, with a constant depending on ε, for all real
nonprincipal characters including imprimitive ones. -/
def SiegelBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ q : ℕ, [NeZero q] → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ ^ 2 = 1 →
    c / (q:ℝ)^ε ≤ ‖χ.LFunction 1‖

namespace Siegel
open DirichletCharacter

/-- We need a zero only of the pole-removed product. Thus there is no need
for a separate sign or nonvanishing result for ζ to the left of 1. -/
lemma zero_left {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ₂ : χ^2 = 1) {D : ℝ} (hD : 0 < D)
    (hbad : (single χ ↑(1-D : ℝ)).re < 0) :
    ∃ d : ℝ, 0 < d ∧ d ≤ D ∧ single χ ↑(1-d : ℝ) = 0 := by
  have hs := positive_single hχ₂
  have hr := hs.re_pos (lt_add_of_pos_right 1 hD)
  have hc : Continuous (fun t : ℝ ↦ (single χ t).re) :=
    Complex.continuous_re.comp ((diff_single hχ).continuous.comp Complex.continuous_ofReal)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show 1-D ≤ 1+D by linarith)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hbad.le, hr.le⟩)
  change (single χ t).re = 0 at he
  have hz : single χ t = 0 := Complex.ext he (hs.real (diff_single hχ) t)
  have ht₁ : t < 1 := by
    rcases lt_trichotomy t 1 with h|rfl|h
    · exact h
    · simp only [single, Complex.ofReal_one, regZeta_one, one_mul] at hz
      exact (LFunction_apply_one_ne_zero hχ hz).elim
    · exact ((hs.re_pos h).ne' he).elim
  refine ⟨1-t, sub_pos.mpr ht₁, by linarith [ht.1], ?_⟩
  rwa [sub_sub_cancel]

/-- A convenient final weakening of the exponent. -/
lemma weaken {n : ℕ} [NeZero n] {a ε c x : ℝ} (hx : 0 ≤ x) (ha : a ≤ ε)
    (h : c ≤ x * (n:ℝ)^a) : c / (n:ℝ)^ε ≤ x := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^ε)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr NeZero.one_le) ha) hx)

end Siegel

open Siegel DirichletCharacter

/-- **Siegel's theorem** (ineffective). -/
theorem siegel_bound : SiegelBound := by
  intro ε hε
  let a := min (ε/2) 1
  have ha : 0 < a := lt_min (by positivity) zero_lt_one
  have ha₁ : a ≤ 1 := min_le_right ..
  have ha₂ : 2*a ≤ ε := by linarith [show a ≤ ε/2 from min_le_left ..]
  have hae : a ≤ ε := by linarith
  obtain ⟨C, hC, hb₁, hb₂⟩ := disk_bounds
  obtain ⟨N, lower⟩ := power_residue ha
  have hD := radius_pos N
  by_cases good : ∀ q : ℕ, [NeZero q] → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → χ^2 = 1 → 0 ≤ (single χ ↑(1-radius N : ℝ)).re
  · -- No exceptional character is needed.
    refine ⟨radius N / (1024*C), by positivity, ?_⟩
    intro q hq χ hχ hχ₂
    have hl := lower hC (Nat.one_le_cast.mpr (NeZero.one_le (n := q))) hD le_rfl
      (positive_single hχ₂) (diff_single hχ) (hb₁ q χ hχ) (good q χ hχ hχ₂)
    rw [single, regZeta_one, one_mul] at hl
    exact weaken (norm_nonneg _) hae hl
  · -- Fix a single character and zero, independently of the varying ψ.
    push Not at good
    obtain ⟨q, hq, χ, hχ, hχ₂, hbad⟩ := good
    obtain ⟨d, hd, hd', hz⟩ := zero_left hχ hχ₂ hD hbad
    have hqp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hp : 0 < ‖χ.LFunction 1‖ := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)
    obtain ⟨K, hK, hK'⟩ := prime_factor_loss ha
    let c₁ := ‖χ.LFunction 1‖ / (K * (q:ℝ)^a)
    let c₂ := (d / (1024*C)) / (‖χ.LFunction 1‖ * ((q:ℝ)^a)^2 / a)
    refine ⟨min c₁ c₂, lt_min (by unfold c₁; positivity) (by unfold c₂; positivity), ?_⟩
    intro r hr ψ hψ hψ₂
    have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rcases eq_or_ne (mix χ ψ) 1 with hm|hm
    · -- The class induced from the same primitive character.
      apply weaken (norm_nonneg _) hae
      refine (min_le_left ..).trans ?_
      unfold c₁
      rw [div_le_iff₀ (by positivity : 0 < K * (q:ℝ)^a)]
      calc
        _ ≤ ‖ψ.LFunction 1‖ * (4:ℝ)^(q*r).primeFactors.card := induced_cmp hχ hχ₂ hψ hm
        _ ≤ ‖ψ.LFunction 1‖ * (K * ((q*r:ℕ):ℝ)^a) :=
          mul_le_mul_of_nonneg_left (hK' _ (NeZero.pos _)) (norm_nonneg _)
        _ = _ := by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; ring
    · -- All three characters are nonprincipal. The four-factor product vanishes at 1-d.
      have hsign : 0 ≤ (double χ ψ ↑(1-d : ℝ)).re := by rw [double, hz, zero_mul, Complex.zero_re]
      have hl := lower hC (Nat.one_le_cast.mpr (NeZero.one_le (n := q*r))) hd hd'
        (positive_double hχ₂ hψ₂) (diff_double hχ hψ hm) (hb₂ q r χ ψ hχ hψ hm) hsign
      simp only [double, single, regZeta_one, one_mul, norm_mul] at hl
      apply weaken (norm_nonneg _) ha₂
      refine (min_le_right ..).trans ?_
      unfold c₂
      rw [div_le_iff₀ (by positivity : 0 < ‖χ.LFunction 1‖ * ((q:ℝ)^a)^2 / a)]
      refine hl.trans ?_
      calc
        _ ≤ ‖χ.LFunction 1‖ * (‖ψ.LFunction 1‖ * (((q*r:ℕ):ℝ)^a / a)) * ((q*r:ℕ):ℝ)^a := by
          gcongr; exact L_one_upper _ hm ha ha₁
        _ = _ := by
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), two_mul,
            Real.rpow_add (by positivity : 0 < (r:ℝ))]
          ring

end E970
