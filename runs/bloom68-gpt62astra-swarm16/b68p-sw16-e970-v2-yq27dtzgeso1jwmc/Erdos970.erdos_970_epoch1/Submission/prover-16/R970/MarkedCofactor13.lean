import Submission.R970.MarkedAlign13
import Submission.R970.MarkedEuler13
import Submission.R970.MarkedHarm13
import Submission.R970.MarkedPrime13

/-! # Rough cofactors in a proportional window

A lower bound uniform in any forbidden prime set below `T^(1-η)`. Products `g*p`
use the harmonic window of rough `g` and primes `p` in a fixed proportional interval.
The prime exceeds *all* admissible `g`, so different pairs give distinct integers.
-/

namespace Erdos970.MarkedSmall
open Finset Real Filter

/-- Finite packing at fixed `G`: each `g`-row has a large prime factor exceeding every
`g'` in the family, and avoiding the forbidden primes. -/
theorem distinct_prime_packing {T Y : ℝ} {G F : Finset ℕ}
    (hF : ∀ p ∈ F, p.Prime) (hG : ∀ g ∈ G, 0 < g ∧ ∀ q ∈ F, ¬ q ∣ g)
    (hsep : ∀ g ∈ G, ∀ p ∈ primesIoc (T / g) (Y / g), (∀ g' ∈ G, g' < p) ∧ p ∉ F) :
    (∑ g ∈ G, (primesIoc (T / g) (Y / g)).card) ≤ (roughIoc F T Y).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun gp : (_ : ℕ) × ℕ => gp.1 * gp.2)
  · rintro ⟨g,p⟩ h
    obtain ⟨hg,hp⟩ := mem_sigma.mp h
    obtain ⟨hprime, h₁, h₂⟩ := mem_primesIoc.mp hp
    obtain ⟨hgpos, hgR⟩ := hG g hg
    have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
    apply mem_roughIoc.mpr
    refine ⟨Nat.mul_pos hgpos hprime.pos, ?_, ?_, fun q hq hqgp => ?_⟩
    · rw [div_lt_iff₀ hgr, mul_comm] at h₁
      exact_mod_cast h₁
    · rw [le_div_iff₀ hgr, mul_comm] at h₂
      exact_mod_cast h₂
    · have hd := ((hF q hq).dvd_mul.mp hqgp).resolve_left (hgR q hq)
      have he : q = p := (Nat.prime_dvd_prime_iff_eq (hF q hq) hprime).mp hd
      exact (hsep g hg p hp).2 (he ▸ hq)
  · rintro ⟨g,p⟩ h ⟨g',p'⟩ h' heq
    obtain ⟨hg,hp⟩ := mem_sigma.mp h
    obtain ⟨hg',hp'⟩ := mem_sigma.mp h'
    change g * p = g' * p' at heq
    have hpr := (mem_primesIoc.mp hp).1
    have hd : p ∣ g' * p' := heq ▸ dvd_mul_left p g
    have hnd : ¬p ∣ g' := Nat.not_dvd_of_pos_of_lt (hG g' hg').1 ((hsep g hg p hp).1 g' hg')
    have hpp' : p = p' := (Nat.prime_dvd_prime_iff_eq hpr (mem_primesIoc.mp hp').1).mp ((hpr.dvd_mul.mp hd).resolve_left hnd)
    subst p'
    cases Nat.eq_of_mul_eq_mul_right hpr.pos heq
    rfl

/-- The proportional-window count, uniform in the finite sifting set. -/
theorem eventually_roughIoc_lower (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) →
      (∀ p ∈ F, (p : ℝ) ≤ T ^ (1 - η)) →
      (η / 80) * T * eulerV F ≤ ((roughIoc F T ((18/11 : ℝ)*T)).card : ℝ) := by
  classical
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp eventually_primesIoc_lower
  have hβ : 0 < (1 - η/4) := by linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hβ).eventually_ge_atTop (max 2 X₀)] with T hT hTX
  intro F hF hFT
  let G := (Finset.Icc 1 ⌊T ^ (η / 4)⌋₊).filter fun g => ∀ p ∈ F, ¬p ∣ g
  have hTpos : 0 < T := zero_lt_one.trans hT
  have hgdata {g} (hg : g ∈ G) : 0 < g ∧ (g : ℝ) ≤ T ^ (η / 4) ∧ ∀ p ∈ F, ¬p ∣ g := by
    obtain ⟨hg,hpg⟩ := mem_filter.mp hg
    obtain ⟨hg₁,hg₂⟩ := mem_Icc.mp hg
    exact ⟨hg₁, (Nat.le_floor_iff (Real.rpow_nonneg hTpos.le _)).mp hg₂, hpg⟩
  have hlow {g} (hg : g ∈ G) : T ^ (1 - η / 4) ≤ T / (g : ℝ) := by
    rw [Real.rpow_sub hTpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hTpos.le (by exact_mod_cast (hgdata hg).1) (hgdata hg).2.1
  have hsep (g : ℕ) (hg : g ∈ G) (p : ℕ)
      (hp : p ∈ primesIoc (T / g) (((18/11 : ℝ)*T)/g)) :
      (∀ g' ∈ G, g' < p) ∧ p ∉ F := by
    have hl : T ^ (1 - η/4) < p := (hlow hg).trans_lt (mem_primesIoc.mp hp).2.1
    constructor
    · intro g' hg'
      have hcmp : T ^ (η/4) ≤ T ^ (1-η/4) := Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)
      exact_mod_cast ((hgdata hg').2.1.trans hcmp).trans_lt hl
    · intro hpf
      exact hl.not_ge ((hFT p hpf).trans (Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)))
  have hcard := distinct_prime_packing hF (fun g hg => ⟨(hgdata hg).1,(hgdata hg).2.2⟩) hsep
  have hrow (g : ℕ) (hg : g ∈ G) :
      (T / (20 * log T)) * (1 / (g : ℝ)) ≤
        ((primesIoc (T / g) (((18/11 : ℝ)*T)/g)).card : ℝ) := by
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (hgdata hg).1
    have hX := hX₀ (T/g) ((le_max_right 2 X₀).trans (hTX.trans (hlow hg)))
    have hy := (le_max_left 2 X₀).trans (hTX.trans (hlow hg))
    rw [mul_div_assoc]
    apply le_trans ?_ hX
    have hlog := Real.log_le_log (by linarith : 0 < T/g) (div_le_self hTpos.le hg1)
    have hlog' : 0 < log (T/g) := Real.log_pos (by linarith)
    calc
      _ = ((1/20) * (T/g)) / log T := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlog' hlog
  have hharm := rough_harmonic_lower_log_rpow F hF T (4 / η) hTpos
  have hrep : 1 / (4 / η) = η / 4 := by field_simp
  rw [hrep] at hharm
  have hlogT := Real.log_pos hT
  calc
    _ = T / (20 * log T) * ((∏ p ∈ F, (1 - 1/(p:ℝ))) * (log T/(4/η))) := by
      unfold eulerV
      field_simp
      ring
    _ ≤ T / (20 * log T) * ∑ g ∈ G, 1 / (g : ℝ) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = _ := mul_sum ..
    _ ≤ ∑ g ∈ G, ((primesIoc (T/g) (((18/11:ℝ)*T)/g)).card : ℝ) := sum_le_sum hrow
    _ ≤ _ := by exact_mod_cast hcard

end Erdos970.MarkedSmall
