import Submission.R970.MarkedArea13
import Submission.R970.GraphRange1

/-!
# Signed marked area on the exact terminal prime windows

The area identity is definitional, not just equality modulo endpoints. For `R ≥ 2`
we use the witnesses of `GraphRange1.terminal_windows` itself. For `0 ≤ R < 2`
`full_prime_window` still gives exact widths; no log-integral bound is asserted there.
-/

namespace Erdos970.MarkedSmall
open GraphRange1 Finset MeasureTheory Filter

/-- The two definitions measure the very same signed preimage, even for `m = 0`. -/
theorem smallGraphLen_eq_terminalSlice (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) :
    smallGraphLen a b R Q m = volume.real (terminalSlice a b R Q m) := rfl

/-- Algebraic width for either sign. Empty and touching slices both have zero width. -/
theorem smallGraphLen_eq_clippedWidth {a m : ℤ} {b : ℕ} {R Q : ℝ} (hm : m ≠ 0) :
    smallGraphLen a b R Q m = max
      (rightEnd (9/5*R) (zLo a b R Q) (zHi a b R Q) m -
       leftEnd (11/10*R) (zLo a b R Q) (zHi a b R Q) m) 0 := length_slice hm

theorem smallGraphM_ne_zero {F S : Finset ℕ} {e : ℕ} {Q J : ℝ} {m : ℤ}
    (hm : m ∈ smallGraphM F e S Q J) : m ≠ 0 :=
  Int.natAbs_pos.mp (mem_roughIoc.mp (mem_alignedIoc.mp (mem_smallGraphM.mp hm)).1).1

/-- Exactly the row returned by `terminal_windows`, with its width written in p13 notation. -/
abbrev TerminalWidthRow (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) (u v : ℝ) : Prop :=
  11/10*R ≤ u ∧ u ≤ v ∧ v ≤ 9/5*R ∧ v - u = smallGraphLen a b R Q m ∧
    PrimeRange (terminalBag a b R Q m) u v

/-- Any finite nonzero family: no endpoint loss in the sum, nor an assumption about primes. -/
theorem smallGraph_terminal_windows (a : ℤ) (b : ℕ) (Q : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (M : Finset ℤ) (hM : ∀ m ∈ M, m ≠ 0) : ∃ u v : ℤ → ℝ,
    (∀ m ∈ M, TerminalWidthRow a b R Q m (u m) (v m)) ∧
    (∑ m ∈ M, smallGraphLen a b R Q m) = ∑ m ∈ M, (v m - u m) ∧
    (2 ≤ R → (∑ m ∈ M, (v m - u m)) / (2 * Real.log R) ≤
      ∑ m ∈ M, ∫ y in u m..v m, 1 / Real.log y) := by
  have total {u v : ℤ → ℝ} (hw : ∀ m ∈ M, TerminalWidthRow a b R Q m (u m) (v m)) :
      (∑ m ∈ M, smallGraphLen a b R Q m) = ∑ m ∈ M, (v m - u m) :=
    sum_congr rfl fun m hm => (hw m hm).2.2.2.1.symm
  by_cases h₂ : 2 ≤ R
  · obtain ⟨u, v, hw, hli⟩ := terminal_windows a b Q h₂ M hM
    refine ⟨u, v, hw, total hw, fun _ => ?_⟩
    rw [← total hw]
    exact hli
  · have row (m : ℤ) (hm : m ∈ M) : ∃ x y : ℝ, TerminalWidthRow a b R Q m x y :=
      full_prime_window (show 11/10*R ≤ 9/5*R by linarith) (hM m hm)
    choose! u v hw using row
    exact ⟨u, v, hw, total hw, fun h => (h₂ h).elim⟩

/-- The marked area lower bound, on the actual prime windows and with the same `areaGain`.
The width bound holds for every positive radius; only the integral estimate needs `2 ≤ R`. -/
theorem eventually_smallGraph_terminal_windows (J : ℝ) (hJ : 1 ≤ J) (t : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ {b e : ℕ} {S F : Finset ℕ} {a : ℤ} {R : ℝ},
      0 < b → 0 < R → (b:ℝ)+|(a:ℝ)|/R ≤ Q^J → (e=1 ∨ e=2) →
      (∀ p ∈ F, p.Prime ∧ (p ≤ b ∨ (p:ℝ) ≤ (2*Q)^(1/3:ℝ))) → (∀ p ∈ F, ¬p ∣ e) →
      areaMarkSet S Q → (∀ s ∈ S, ∀ p ∈ F, ¬p ∣ s) → t ≤ ∑ s ∈ S, 1/(s:ℝ) →
      let M := smallGraphM F e S Q J
      let B := areaGain J t * b * R * Q * eulerV F
      ∃ u v : ℤ → ℝ, (∀ m ∈ M, TerminalWidthRow a b R Q m (u m) (v m)) ∧
        B ≤ ∑ m ∈ M, (v m - u m) ∧
        (2 ≤ R → B / (2 * Real.log R) ≤ ∑ m ∈ M, ∫ y in u m..v m, 1 / Real.log y) := by
  filter_upwards [eventually_smallGraph_area J hJ t] with Q harea
  intro b e S F a R hb hR hK he hF heF hS hSF ht
  obtain ⟨u, v, hw, hsum, hli⟩ := smallGraph_terminal_windows a b Q hR.le
    (smallGraphM F e S Q J) (fun _ hm => smallGraphM_ne_zero hm)
  have hwidth := (harea hb hR hK he hF heF hS hSF ht).trans_eq hsum
  refine ⟨u, v, hw, hwidth, fun h₂ => ?_⟩
  exact (div_le_div_of_nonneg_right hwidth (mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith only [h₂])))).trans (hli h₂)

end Erdos970.MarkedSmall
