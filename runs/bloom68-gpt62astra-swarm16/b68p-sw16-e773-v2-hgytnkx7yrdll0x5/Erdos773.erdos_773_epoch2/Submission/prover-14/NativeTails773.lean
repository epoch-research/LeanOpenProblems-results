import Submission.SlotTails773
import Submission.FrameTracePhysical

/-! # Three physical tails on the native half labels

The frame and the arithmetic draw law are both indexed by the same signed triples. Their
coordinates need agree only on the support; off support the frame still gives positive moduli
for the DFT. There is no change of variables or conditioning on a gcd event here.
-/
namespace Erdos773.SlotTails
open MiddleInput TriCRT
noncomputable section

/-- Equality of the two signed coordinates identifies all three pair-product periods, in order. -/
theorem period_of_coords (i : Fin 3) {F : PrimitiveFrame} {y : MiddleInput.Triple}
    (hm : F.m = m y) (hn : F.n = n y) :
    period i F = FrameRectGood.period i (FrameLag.row y) := by
  have e : (F.m, F.n) = FrameLag.row y := Prod.ext hm hn
  rw [← e]
  fin_cases i <;> rfl

/-- Three unconditional squared tails, simultaneously at every dependent bin selector. `fit` is
purely numerical (e.g. `FlatBudgetFit.tail`). Its coefficients are `FrameTraceFit.Cg` and `.Cb`,
exactly the functions of `.slow_coefficients`: for `T = maxTau ((M^1000)^2)` they are
`324*(19683*K^17*T^12)` and `243*(1296*K^5*T^6)`. The cutoff `B` is not part of either one.

The draw law uses the casts of the natural powers `M^998` and `M^1000` to `ℝ`. A law stated
with `(M : ℝ)^998` and `(M : ℝ)^1000` is converted by `simpa only [Nat.cast_pow] using L`.
-/
theorem native_tails {U : Finset FrameLag.Row} {A : FrameLag.Row → Finset ℤ}
    {p : FrameLag.Row → ℝ} {q : FrameLag.Row → ℤ → ℝ} {M R B : ℕ} {K r C : ℝ}
    (L : FrameRectBad.DrawLaw U A p q K ((M:ℝ)^2) ((M^998 : ℕ) : ℝ) ((M^1000 : ℕ) : ℝ))
    (hm : 2 ≤ M) (hK : 1 ≤ K) (hk : K ≤ M) (hB : 0 < B) (hBM : B^4 ≤ M) (hBR : B^2 ≤ R)
    (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R) (hg : ∀ u ∈ U, FrameBox.Good u)
    (hR : (R:ℝ) ≤ K*M)
    (hd : ∀ u ∈ U, ∀ j, (M:ℝ)^2/K ≤ (FrameRectGood.mag j u:ℝ) ∧
      (FrameRectGood.mag j u:ℝ) ≤ K*(M:ℝ)^2)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ K*((M^998 : ℕ) : ℝ))
    (F : MiddleInput.Triple → PrimitiveFrame)
    (hF : ∀ y ∈ FrameLag.triplesOf U A, (F y).m = m y ∧ (F y).n = n y)
    (f g h : BoundedWord (M^1000)) (hr : 1 ≤ r)
    (fit : ∀ x : ℝ, x^4 ≤ FrameTraceFit.Cg M K*(1/r^160)^4 +
      FrameTraceFit.Cb M K/B*(20*K^2/(1/r^160))^4 → x ≤ C*(1/r^160 + 1/r^140)) :
    HalfLaw.Tails (FrameLag.triplesOf U A) (FrameRectBad.joint p q) F (M^1000) K f g h
      (1/r^160) (C*(1/r^160 + 1/r^140)) := by
  let _ : NeZero (M^1000) := ⟨pow_ne_zero _ (by omega)⟩
  have hp (j) (y) (hy : y ∈ FrameLag.triplesOf U A) :=
    period_of_coords j (hF y hy).1 (hF y hy).2
  have hr0 := zero_lt_one.trans_le hr
  have hτ : 0 < 1/r^160 := by positivity
  apply tails_of_trace _ F _ f g h K _ _ _ hF (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
    hK hτ ((div_le_one (pow_pos hr0 _)).2 (one_le_pow₀ hr)) _ _ fit
  · intro j y hy
    rw [hp j y hy]
    exact FrameTraceFit.period_le_N hm (zero_lt_one.trans_le hK) hk _ j
      (hd _ (FrameLag.mem_triplesOf.mp hy).1)
  · intro j w c ξ hunit hcoef hsup
    exact FrameTraceFit.trace_fourth L j hm hK hk hB hBM hBR hbox hg hR hd ha
      (fun y => period j (F y)) (hp j) w.val w.bound w.off
      (show 0 ≤ 20*K^2/(1/r^160) by positivity) c ξ hunit hcoef hsup

end
end Erdos773.SlotTails
