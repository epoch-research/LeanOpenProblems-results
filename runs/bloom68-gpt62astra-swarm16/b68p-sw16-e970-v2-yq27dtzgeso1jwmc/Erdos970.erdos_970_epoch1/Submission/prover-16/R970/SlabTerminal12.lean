import Submission.R970.SlabSteering12
import Submission.R970.PrimeTerminal2

/-! # Terminal prime mass on the evaluated boxes

Get the radius of each tag from a routed *source product*, before invoking
`Config.extract_routed`. One bound on `H` pays for every such radius.
-/
namespace Slab12
open Finset Real Filter MarkedBox12 Forced12

/-- Coefficient in the fee for the full terminal prime interval. -/
noncomputable def terminalGain : ℝ := log 2 / 400

lemma terminalGain_pos : 0 < terminalGain :=
  div_pos (log_pos (by norm_num : (1 : ℝ) < 2)) (by norm_num)

private lemma eventually_log_hundred : ∀ᶠ H : ℕ in atTop, 100 ≤ log (H : ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

/-- Pay the fee simultaneously on all tags. No `Certified` family, prime
estimate on a thin cell, or external radius hypothesis is needed. -/
theorem eventually_terminal_fee : ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H → Odd B.s →
    ∀ {c : ℝ} {hc : 0 ≤ c} {hE : Flow6.MassError c} (cut : ℝ) (I : Finset ℕ),
    (∀ d ∈ I, B.Routed hc hE cut d) → ∀ T ∈ B.tags (I.image Nat.primeFactorsList),
    terminalGain / log H ≤ harmonic (B.terms T) := by
  filter_upwards [Erdos970.PrimeTerminal2.uniform_window_nat, eventually_log_hundred]
    with H fee hlarge
  rintro B rfl hs c hc hE cut I hI T hT
  have radius : (B.D : ℝ)^(37/100 : ℝ) ≤ T.R B.η B.X ∧
      T.R B.η B.X ≤ (B.D : ℝ)^(43/100 : ℝ) := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hT
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hv
    obtain ⟨_, seed, steered, _⟩ := (hI d hd).unpack B hs hlarge
    exact seed.macro_radius B hlarge steered
  rw [show (0.37 : ℝ) = 37/100 by norm_num, show (0.43 : ℝ) = 43/100 by norm_num] at fee
  have h := fee (T.R B.η B.X) radius.1 radius.2 (B.terms T) (by
    intro p hp hl hu
    exact (mem_interval (T.R_pos B.η B.hX)).mpr
      ⟨hp, by linarith only [hl], by linarith only [hu]⟩)
  simpa only [terminalGain, MarkedBox12.harmonic, one_div] using h

/-- Direct extraction on the canonical factor lists of a routed product set. -/
theorem eventually_terminal : ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H → Odd B.s →
    ∀ {c : ℝ} {hc : 0 ≤ c} {hE : Flow6.MassError c} (cut M : ℝ) (I : Finset ℕ),
    cut < exp ((39/100)*B.lo) → M ≤ harmonic I → (∀ d ∈ I, B.Routed hc hE cut d) →
    B.Certified (I.image Nat.primeFactorsList) cut (terminalGain*M / log H) := by
  filter_upwards [eventually_terminal_fee, eventually_log_hundred] with H fee hlarge
  intro B hD hs c hc hE cut M I hcut hM hI
  have hL : 100 ≤ B.L := by simpa only [Config.L, hD] using hlarge
  have hβ : 0 ≤ terminalGain / log H := div_nonneg terminalGain_pos.le (by linarith only [hlarge])
  rw [show terminalGain*M / log H = M*(terminalGain / log H) by ring]
  exact B.extract_routed I hs hL hI hcut hM hβ (fee B hD hs cut I hI)

/-- Existential terminal interface for the actual flow. -/
theorem terminal_mass : ∃ g₂ > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H → Odd B.s →
    ∀ (cut M : ℝ) (I : Finset ℕ), cut < exp ((39/100)*B.lo) → M ≤ harmonic I →
    (∀ d ∈ I, B.Routed actualC_nn actualC_error cut d) →
    B.Certified (I.image Nat.primeFactorsList) cut (g₂*M / log H) := by
  refine ⟨terminalGain, terminalGain_pos, ?_⟩
  filter_upwards [eventually_terminal] with H term
  exact fun B hD hs cut M I => term B hD hs cut M I

/-- Uniform macro-to-certified mass. Both gains and the threshold in `H`
precede the configuration; in particular there is no loss depending on `s`. -/
theorem certified_mass : ∃ g > (0 : ℝ), ∀ᶠ H : ℕ in atTop, ∀ B : Config, B.D = H → Odd B.s →
    ∀ (cut M : ℝ) (I : Finset ℕ) (y t : ℕ → ℝ), cut < exp ((39/100)*B.lo) →
    M ≤ harmonic I → (∀ d ∈ I, Macro B cut d (y d) (t d)) →
    ∃ S : Finset (List ℕ), B.Certified S cut (g*M / log H) := by
  refine ⟨terminalGain * steeringGain, mul_pos terminalGain_pos steeringGain_pos, ?_⟩
  filter_upwards [eventually_steer, eventually_terminal] with H steer term
  intro B hD hs cut M I y t hcut hM hI
  obtain ⟨U, hU, hr⟩ := steer B hD cut M I y t hM hI
  refine ⟨U.image Nat.primeFactorsList, ?_⟩
  rw [mul_assoc]
  exact term B hD hs cut (steeringGain*M) U hcut hU hr

end Slab12
