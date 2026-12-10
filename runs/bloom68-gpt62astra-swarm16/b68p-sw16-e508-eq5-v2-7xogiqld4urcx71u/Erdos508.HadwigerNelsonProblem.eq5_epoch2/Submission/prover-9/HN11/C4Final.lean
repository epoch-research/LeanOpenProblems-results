import Submission.HN11.C4Cover
import Submission.HN11.C4Rim
import Submission.HN.HNTemp.C4Gaps15

/-! Nondegenerate C4 is impossible; the remaining degeneracy supplies an actual binary rim. -/
noncomputable section
namespace HN11.C4
open MeasureTheory Measure Set Filter Function Metric
open HNC4Shape (keepHue Qs)
open scoped Topology ENNReal Real

variable [MeasurableSpace Circle] [BorelSpace Circle]
  (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {κ : Type*} {c : ℂ → κ} {hue : κ} {x : ℂ}

/-- Given the limiting quad law, one of the two double-type weights vanishes
almost everywhere on the physical circle. -/
theorem collapse_weights {w : Fin 3 → Circle → ℝ}
    (hw : ∀ i, Measurable (w i)) (ht : ∀ᵐ u ∂μ, ∑ i, w i u = 1) (hn : ∀ i u, 0 ≤ w i u)
    (hs : ∀ᵐ u ∂μ, w 2 u + w 2 (R16Mask.R*u) ≤ 1)
    (hf : ∀ᵐ p ∂μ.prod μ, 0 < w 0 p.1 → 0 < w 1 p.2 → c (x + (p.1:ℂ) + (p.2:ℂ)) = hue)
    (hp : ∀ z v : ℂ, ‖z - v‖ = 1 → c z ≠ c v) {r : ℝ} (hr : 0 < r)
    (hh : ∀ᵐ z ∂volume, z ∈ ball x r → c z ≠ hue) : w 0 =ᵐ[μ] 0 ∨ w 1 =ᵐ[μ] 0 := by
  let P (i : Fin 3) := {u | 0 < w i u}
  have hP (i) : MeasurableSet (P i) := measurableSet_lt measurable_const (hw i)
  have imp (i : Fin 3) (e : μ (P i) = 0) : w i =ᵐ[μ] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 e] with u hu
    exact (hn i u).antisymm' (not_lt.mp hu)
  by_contra! e
  have hp0 : 0 < μ (P 0) := bot_lt_iff_ne_bot.2 (mt (imp 0) e.1)
  have hp1 : 0 < μ (P 1) := bot_lt_iff_ne_bot.2 (mt (imp 1) e.2)
  have hf' : ∀ᵐ p ∂(μ.restrict (P 0)).prod (μ.restrict (P 1)), c (x+R16Mask.rimSum p) = hue := by
    rw [Measure.prod_restrict, ae_restrict_iff' ((hP 0).prod (hP 1))]
    exact hf.mono fun t h ht => by simpa only [R16Mask.rimSum,add_assoc] using h ht.1 ht.2
  obtain ⟨h0,h1,hneg⟩ := HNSelf15.three_gaps (hP 0).nullMeasurableSet (hP 1).nullMeasurableSet hp0 hp1 hp hf' hr hh
  exact no_weighted_cover μ R16Mask.R_cube w hw ht hn hs h0 h1 hneg

include μ in
/-- Even when profiles on the bounded real argument window are not periodic,
their positivity masses vanish in the same branch as on the actual circle. -/
theorem collapse_angles {w : Fin 3 → ℝ → ℝ}
    (hw : ∀ i, Measurable (w i))
    (ht : ∀ᵐ a ∂ R16Radian.m, ∑ i, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
    (hs : ∀ᵐ a ∂ R16Radian.m, w 2 a + w 2 (turn a) ≤ 1)
    (hf : ∀ᵐ p ∂ R16Radian.m.prod R16Radian.m, 0 < w 0 p.1 → 0 < w 1 p.2 →
      c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) = hue)
    (hp : ∀ z v : ℂ, ‖z-v‖=1 → c z ≠ c v) {r : ℝ} (hr : 0 < r)
    (hh : ∀ᵐ z ∂volume, z ∈ ball x r → c z ≠ hue) :
    w 0 =ᵐ[R16Radian.m] 0 ∨ w 1 =ᵐ[R16Radian.m] 0 := by
  let W (i : Fin 3) := w i ∘ R16Radian.arg
  have he (t : Circle) : turn (R16Radian.arg t) = R16Radian.arg (R16Mask.R*t) := by
    simp only [turn,Circle.exp_add,R16Radian.arg,Circle.exp_arg,R16Mask.R,mul_comm]
  have H := (R16Radian.ae_arg_iff μ).mp hs
  have Hf := (R16Radian.ae_pair_arg_iff μ).mp hf
  have zz := collapse_weights μ (w := W) (fun i => (hw i).comp R16Radian.arg_meas)
    ((R16Radian.ae_arg_iff μ).mp ht) (fun i u => hn i (R16Radian.arg u))
    (by simpa only [W, Function.comp_apply, he] using H) (by simpa only [W, Function.comp_apply,
      Prod.map_fst, Prod.map_snd, R16Radian.arg, Circle.exp_arg] using Hf) hp hr hh
  exact zz.imp (R16Radian.ae_arg_iff μ).mpr (R16Radian.ae_arg_iff μ).mpr

/-- Complete C4 branch, starting with the stabilized four-cycle and approximate
palettes, converging centers, and a ball essentially missing the fifth hue. -/
theorem quad_binary {c : ℂ → Fin 5} {σ : Equiv.Perm (Fin 5)} {xn : ℕ → ℂ} {P : ℕ → ℝ → Finset (Fin 5)}
    (hP : ∀ n, AEMeasurable (P n) R16Radian.m) (hper : ∀ n, Periodic (P n) (2*π))
    (he : Tendsto (fun n => R16Radian.m.real (HNShape.errors .quad σ (P n))) atTop (𝓝 0))
    (hR : ∀ n, ∀ᵐ a ∂ R16Radian.m, Disjoint (P n a) (P n (a+π/3)))
    (hx : Tendsto xn atTop (𝓝 x)) (hc : AEMeasurable c volume)
    (ha : ∀ n, ∀ᵐ p ∂ R16Radian.m.prod R16Radian.m, c (xn n + (Circle.exp p.1:ℂ) + (Circle.exp p.2:ℂ)) ∉ P n p.1)
    (hp : ∀ z v : ℂ, ‖z-v‖ = 1 → c z ≠ c v) {r : ℝ} (hr : 0 < r)
    (hh : ∀ᵐ z ∂volume, z ∈ ball x r → c z ≠ σ 4) :
    ∃ j : Fin 2, Injective (keepHue σ j) ∧ ∃ g b, R16Mask.BinaryRim μ g c (keepHue σ j) x b := by
  obtain ⟨_,w,L,H,F,C⟩ := quad_radian_limit μ hP hper he hR hx hc ha
  exact C (collapse_angles μ L.meas L.total (fun i a => (L.range i a).1) H F hp hr hh)

end HN11.C4
