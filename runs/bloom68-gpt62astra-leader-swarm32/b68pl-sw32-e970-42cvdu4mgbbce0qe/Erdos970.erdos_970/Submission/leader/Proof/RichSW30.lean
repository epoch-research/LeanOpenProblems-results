import Submission.Proof.ActualAll14
import Submission.Proof.Rate13
import Submission.Proof.BridgeFullNat2
import Submission.Proof.RichLink30
import Submission.Proof.ClipFiscal2

/-! # Unconditional short-progression cancellation for restricted Möbius coefficients

The unrestricted Siegel–Walfisz bound uses the checked real-character Siegel
lower bound, normalized character modes and the finite log-frequency window.
The restricted prime mask can be chosen separately for every row. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.RichSW30
open Filter Restrict30
open scoped ArithmeticFunction.Moebius Classical

theorem modes : RealNat11.AllModes := by
  intro K A
  obtain ⟨k,hk⟩ := Actual14.all_LSeries (A:ℝ)
  refine ⟨k,?_⟩
  filter_upwards [hk (K:ℝ) (by positivity), eventually_ge_atTop (0:ℝ)] with L h hL
  intro q hq hqL χ t ht
  simp only [Real.rpow_natCast, Real.rpow_neg hL] at h
  exact h q (Nat.pos_of_ne_zero (NeZero.ne q)) hqL χ t ht

/-- Arbitrary log powers for unrestricted Möbius against all tested characters. -/
theorem characters : RealNat11.NaturalCharacters (fun n ↦ (μ n:ℝ)) :=
  RealNat11.modes_to_nat modes Fejer13.short_nat

/-- Actual unit progression variant for the unrestricted coefficients. -/
theorem full : Shelf2.Full := Shelf2.full_of_naturalCharacters characters

/-- Weighted cancellation for any prime subset on every tested relative window. -/
theorem weighted (F K : ℕ) : ∀ᶠ x : ℕ in atTop, ∀ y q : ℕ, x ≤ y → y ≤ 2*x → 0 < q →
    (q:ℝ) ≤ (Real.log x)^K → (x:ℝ)/(Real.log x)^F ≤ (y:ℝ)-x → ∀ (S : Set ℕ) (r : (ZMod q)ˣ),
    |∑ n ∈ ap x y r, mu S n * ((n:ℝ)/n.totient)| ≤ ((y:ℝ)-x)/((q:ℝ)*(Real.log x)^(0.25:ℝ)) :=
  RichLink30.weighted full F K

/-- Every inclusive signed subinterval of a dyad, including singletons. -/
theorem dyadic (F K : ℕ) : ∀ᶠ M : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log M)^K →
    ∀ S : Set ℕ, ClipCount31.APBound (fun m : ℤ ↦ Shelf2.coeff S m.toNat) M (2*(M:ℤ)-1) (q:ℤ)
      (((Real.log M)^(0.25:ℝ))⁻¹) ((M:ℝ)/((q:ℝ)*(Real.log M)^F)) :=
  Shelf2.ap_bound full RichLink30.actualShelves F K

/-- Ambient real scale for the actual small-denominator box, no analytic premises. -/
theorem ambient {δ : ℝ} (hδ : 0 < δ) (F T : ℕ) : ∀ᶠ Y : ℝ in atTop, ∀ M q : ℕ,
    Y^δ ≤ (M:ℝ) → 0 < q → (q:ℝ) ≤ (Real.log Y)^T → ∀ S : Set ℕ,
    ClipCount31.APBound (fun m : ℤ ↦ Shelf2.coeff S m.toNat) M (2*(M:ℤ)-1) (q:ℤ)
      (((Real.log Y)^(0.2:ℝ))⁻¹) ((M:ℝ)/((q:ℝ)*(Real.log Y)^F)) :=
  Shelf2.ambient full RichLink30.actualShelves hδ F T

end Erdos970.RichSW30
