import Submission.HN11.C4Limit
import Submission.HN.R16RadianMask

/-! # Consumers on Haar directions and on the unnormalized radian window

A vanished doublet gives a binary rim at the *same* limiting center. On the radian
window the limiting weight is not presumed periodic: its successor uses `turn`.
-/

noncomputable section
namespace HN11.C4
open MeasureTheory Measure Set Filter Function
open HNC4Shape (Qs keepHue keepIndex)
open scoped ENNReal Real Topology

variable [MeasurableSpace Circle] [BorelSpace Circle]
  (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {σ : Equiv.Perm (Fin 5)} {xn : ℕ → ℂ} {x : ℂ} {c : ℂ → Fin 5}

/-- On Haar directions no new profiles are required for binary selection: the returned
weights are precisely the two retained components of the supplied C4 limit. -/
theorem circle_binary_of_zero {P : ℕ → Circle → Finset (Fin 5)} {φ w}
    (L : HNC4Weak.Limit μ (Qs σ P) φ w) (D : HNC4Shape.Partition μ (Qs σ P))
    (hz : w 0 =ᵐ[μ] 0 ∨ w 1 =ᵐ[μ] 0)
    (hr : ∀ n, ∀ᵐ t ∂μ, Disjoint (P n t) (P n (R16Mask.R * t)))
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (ha : ∀ n, ∀ᵐ p ∂μ.prod μ, c (xn n + (p.1 : ℂ) + (p.2 : ℂ)) ∉ P n p.1) :
    ∃ j : Fin 2, Injective (keepHue σ j) ∧ ∃ b, R16Mask.BinaryRim μ
      (fun i => w (keepIndex j i)) c (keepHue σ j) x b := by
  obtain ⟨j, hinj, hh, _⟩ := quad_binary_hits L D hz
  let A (i : Bool) (n : ℕ) := Qs σ P (keepIndex j i) (φ n)
  have hne : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
  refine ⟨j, hinj, R16Mask.exists_binary_of_masks (A := A) (fun i n => D.nullMeasurable _ _)
    (fun n => ae_of_all _ fun _ ht => Set.disjoint_left.mp (D.pairwise (φ n) hne) ht) ?_
    (fun i n => HNC4Shape.Qs_rotate _ (hr (φ n))) (fun i => ⟨(L.mass _).meas, (L.mass _).range⟩)
    (fun i => L.tests _) (hx.comp L.strict.tendsto_atTop)
    (fun i => hc.nullMeasurable (measurableSet_singleton _)) ?_⟩
  · simpa only [A, keepIndex, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal hh
  · intro i n
    simpa only [A, Function.comp_apply, R16Mask.rimSum, add_assoc] using HNC4Shape.keep_avoid (σ := σ) j i (ha (φ n))

/-- Sixty-degree successor represented on `(-π,π]`. -/
abbrev turn (a : ℝ) := R16Radian.arg (Circle.exp (a + π / 3))

open R16Radian (m)

/-- For raw radian data it suffices to use the wrapped successor. Binary selection may
reextract the two profiles on Haar space; neither the limiting center nor the actual
plane coloring is changed. This version does not require periodicity of `P`. -/
theorem radian_binary_of_zero {P : ℕ → ℝ → Finset (Fin 5)} {φ w}
    (L : HNC4Weak.Limit m (Qs σ P) φ w) (D : HNC4Shape.Partition m (Qs σ P))
    (hz : w 0 =ᵐ[m] 0 ∨ w 1 =ᵐ[m] 0)
    (hr : ∀ n, ∀ᵐ a ∂m, Disjoint (P n a) (P n (turn a)))
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (ha : ∀ n, ∀ᵐ p ∂m.prod m, c (xn n + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P n p.1) :
    ∃ j : Fin 2, Injective (keepHue σ j) ∧ ∃ g b, R16Mask.BinaryRim μ g c (keepHue σ j) x b := by
  obtain ⟨j, hinj, hh, _⟩ := quad_binary_hits L D hz
  let A (i : Bool) (n : ℕ) := Qs σ P (keepIndex j i) (φ n)
  have hne : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
  exact ⟨j, hinj, R16Radian.binary_of_wrapped μ (A := A) (fun i n => D.nullMeasurable _ _)
    (fun n => ae_of_all _ fun _ ht => Set.disjoint_left.mp (D.pairwise (φ n) hne) ht) hh
    (fun i n => HNC4Shape.Qs_rotate _ (hr (φ n))) (hx.comp L.strict.tendsto_atTop)
    (fun i => hc.nullMeasurable (measurableSet_singleton _))
    (fun i n => HNC4Shape.keep_avoid j i (ha (φ n)))⟩

/-- Concrete analytic C4 result for the radian input of the rim pipeline. The two-sum
AC and rotation invariance are proved using the actual normalized-Haar transport, not
assumed. The physical implication and the conditional binary output use the same `x,c`.
Only the input palettes are periodic. -/
theorem quad_radian_limit {P : ℕ → ℝ → Finset (Fin 5)}
    (hP : ∀ n, AEMeasurable (P n) m) (hper : ∀ n, Periodic (P n) (2 * π))
    (he : Tendsto (fun n => m.real (HNShape.errors .quad σ (P n))) atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ a ∂m, Disjoint (P n a) (P n (a + π / 3)))
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (ha : ∀ n, ∀ᵐ p ∂m.prod m, c (xn n + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P n p.1) :
    ∃ φ w, HNC4Weak.Limit m (Qs σ P) φ w ∧ (∀ᵐ a ∂m, w 2 a + w 2 (turn a) ≤ 1) ∧
      (∀ᵐ p ∂m.prod m, 0 < w 0 p.1 → 0 < w 1 p.2 →
        c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) = σ 4) ∧
      ((w 0 =ᵐ[m] 0 ∨ w 1 =ᵐ[m] 0) → ∃ j : Fin 2, Injective (keepHue σ j) ∧
        ∃ g b, R16Mask.BinaryRim μ g c (keepHue σ j) x b) := by
  have hrot (n) : ∀ᵐ t ∂m, Disjoint (P n t) (P n (turn t)) := by
    simpa only [turn, R16Radian.periodic_arg_exp (hper n)] using hr n
  have hmp : MeasurePreserving turn m m := by
    have h := (R16Radian.arg_mp μ).comp (((measurePreserving_mul_left μ R16Mask.R).smul_measure
      R16Radian.τ).comp (R16Mask.exp_mp μ))
    rw [show turn = R16Radian.arg ∘ (fun t => R16Mask.R * t) ∘ Circle.exp by
      funext a; simp only [turn, Function.comp_apply, R16Mask.R, Circle.exp_add, mul_comm]]
    exact h
  have hp := MeasureTheory.QuasiMeasurePreserving.prodMap (R16Radian.exp_qmp μ) (R16Radian.exp_qmp μ)
  have hac := ((R16Mask.rimSum_ac μ).comp hp).absolutelyContinuous
  obtain ⟨φ, w, L, hw, hf⟩ := exists_quad_limit (u := fun a : ℝ => (Circle.exp a : ℂ))
    hP he (by fun_prop) hac hmp hrot hx hc ha
  exact ⟨φ, w, L, hw, hf, fun hz => radian_binary_of_zero μ L (HNC4Shape.quad_partition hP he)
    hz hrot hx hc ha⟩

end HN11.C4
