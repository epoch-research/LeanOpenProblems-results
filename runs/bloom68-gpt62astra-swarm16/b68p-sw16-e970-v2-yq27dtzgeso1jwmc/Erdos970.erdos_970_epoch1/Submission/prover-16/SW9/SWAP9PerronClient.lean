import Submission.SW9.SWAP9
import Submission.SW9.SWPrincipal9

/-! Optional downstream adapters from Perron9 and SWPrincipal9. The SWAP9
module itself only imports Mathlib. No continuation or `Far` bound is asserted. -/
namespace Erdos970.SWAP
open Filter Real ArithmeticFunction

/-- Given simultaneous continuations at every positive fixed height exponent
and polynomial modulus cap, the Perron interval theorem gives the exact input. -/
theorem nonprincipalIntervals_of_perron
    (hc : ∀ T C : ℝ, 0 < T → 0 < C → ∀ᶠ L : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∃ F : ℂ → ℂ, Perron.Continuation (fun n : ℕ ↦ χ n * (vonMangoldt n : ℂ)) F L T) :
    NonprincipalIntervals := by
  intro A C hA hC
  filter_upwards [hc (4*A+30) C (by linarith) hC, Perron.eventually_interval_le A hA] with L h hP
  intro q _ hq χ hχ
  obtain ⟨F,hF⟩ := h q hq χ hχ
  apply hP (4*A+30) le_rfl (fun n : ℕ ↦ χ n * (vonMangoldt n : ℂ)) F (by simp) _ hF
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc _ ≤ vonMangoldt n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
       _ ≤ Real.log (n : ℝ) := vonMangoldt_le_log
       _ ≤ Real.log (2+(n:ℝ)) := Real.log_le_log hnpos (by linarith)
       _ ≤ _ := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2+n by linarith)]

/-- No height-dependent change of coefficient convention is needed. -/
theorem zetaIntervals_of_far (far : ∀ T : ℝ, 0 < T → SWPrincipal.Far T) : ZetaIntervals :=
  fun A hA ↦ SWPrincipal.eventually_interval_le A (4*A+30) hA le_rfl (far _ (by linarith))

/-- A direct client using actual f209 and f324, with a *single* common threshold. -/
example (hc : ∀ T C : ℝ, 0 < T → 0 < C → ∀ᶠ L : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∃ F : ℂ → ℂ, Perron.Continuation (fun n : ℕ ↦ χ n * (vonMangoldt n : ℂ)) F L T)
    (far : ∀ T : ℝ, 0 < T → SWPrincipal.Far T) (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L^C → ∀ a : (ZMod q)ˣ,
    ∀ u v : ℝ, exp (L/2) ≤ u → u ≤ v → v ≤ exp (2*L) →
    |((primeClass q a u v).card : ℝ) - (∫ t in u..v, 1/Real.log t) / q.totient| ≤ v/L^A := by
  filter_upwards [eventually_prime_count (nonprincipalIntervals_of_perron hc) (zetaIntervals_of_far far)
    A C hA hC] with L h using (fun q _ hq a ↦ h q hq a a.isUnit)

end Erdos970.SWAP
