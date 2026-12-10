import Submission.Proof.Short127Selected

/-! # Converting the existing focus aperture to the short-period input

This handoff takes the line *after identification with the matched physical chart*.
No density estimate on its sparse support is used in the short correlation. -/
namespace Erdos970.Research.Short127
open Finset Focus127 LinePack125 Real Filter
noncomputable section

/-- Fixed numerical constants in front of `exp(C √L log L)` are harmless.
Explicitly uniform in the word, mode, period, and line. -/
theorem focus_size {η C : ℝ} (ep : 0<η) (cn : 0≤C) : ∀ᶠ L : ℝ in atTop,
    11*exp (C*scaleLoss L) ≤ exp (η*L) := by
  have wp : 0<C+1 := by linarith
  filter_upwards [loss_small (show 0<η/(2*(C+1)) by positivity),eventually_ge_atTop (1:ℝ),eventually_ge_atTop (22/η)] with L loss hl big
  have ll : 0 ≤ scaleLoss L := mul_nonneg (sqrt_nonneg _) (log_nonneg hl)
  have e : C*scaleLoss L ≤ η*L/2 := by
    have h := mul_le_mul_of_nonneg_left loss wp.le
    have eqn : (C+1)*(η/(2*(C+1))*L)=η*L/2 := by field_simp
    rw [eqn] at h; linarith
  have ee : 11≤exp (η*L/2) := by have := add_one_le_exp (η*L/2); linarith only [this,(div_le_iff₀ ep).mp big]
  calc _ ≤ exp (η*L/2)*exp (η*L/2) := mul_le_mul ee (exp_le_exp.mpr e) (exp_pos _).le (exp_pos _).le
       _ = _ := by rw [← exp_add]; congr 1; ring

/-- Same line, not a new physical rational. Works for every signed `h`. -/
theorem focus_period {η C : ℝ} (ep : 0<η) (cn : 0≤C) : ∀ᶠ L : ℝ in atTop,
    ∀ (l : Line) (N P m R n : ℕ) (h : ℤ), 0<N → 0<P → 2≤n → (P:ℝ)*exp (-C*scaleLoss L)≤n →
      (n-1)*l.slope.den<P → l.beta.den ∣ l.slope.den → |l.physical m (R%m:ℕ)| ≤ (m:ℚ)*(1+2*P+4*(P:ℚ)^2/(n-1:ℕ)) → m*P≤N →
      (((h:ℚ)*l.beta).den:ℝ)≤exp (η*L) ∧ |(l.physical m (R%m:ℕ):ℝ)|/N ≤ exp (η*L) := by
  filter_upwards [focus_size ep cn,eventually_ge_atTop (1:ℝ)] with L size hl
  intro l N P m R n h np pp rich ct span bd ab vol
  obtain ⟨_,βb,fb⟩ := aperture hl cn pp rich ct span bd ab vol
  have dvd : ((h:ℚ)*l.beta).den ∣ l.beta.den := by simpa using Rat.mul_den_dvd (h:ℚ) l.beta
  have qle : (((h:ℚ)*l.beta).den:ℝ)≤l.beta.den := Nat.cast_le.mpr (Nat.le_of_dvd l.beta.den_pos dvd)
  constructor
  · apply le_trans _ size; linarith [exp_pos (C*scaleLoss L)]
  · apply le_trans _ size; rw [div_le_iff₀ (Nat.cast_pos.mpr np)]; linarith only [fb]

end
end Erdos970.Research.Short127
