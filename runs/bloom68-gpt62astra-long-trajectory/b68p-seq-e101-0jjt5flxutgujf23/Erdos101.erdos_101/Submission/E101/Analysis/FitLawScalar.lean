import Mathlib

/-! # Three independent transverse readings of a finite planar vector

No moment hypotheses. At frequency `(k,l)`, two factorizations of the same
character give `φ(k+l) ψ(l) = φ(k) φ(l) ψ(l)`. Cancel only *near zero*;
subdivide a frequency to extend the identity. The difference of independent
copies then has characteristic function identically one.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Filter
open scoped Topology
noncomputable section

/-- Constancy under one probability law, with no integrability implicit. -/
def AEConstant {Ω E : Type*} [MeasurableSpace Ω] (X : Ω → E) (μ : Measure Ω) : Prop :=
  ∃ e, ∀ᵐ ω ∂μ, X ω = e

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem charFun_linear {X Y : Ω → ℝ} (mx : AEMeasurable X μ) (my : AEMeasurable Y μ)
    (ind : IndepFun X Y μ) (a b : ℝ) :
    charFun (μ.map fun ω ↦ a * X ω + b * Y ω) 1 = charFun (μ.map X) a * charFun (μ.map Y) b := by
  have h : IndepFun (fun ω ↦ a * X ω) (fun ω ↦ b * Y ω) μ :=
    ind.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  simpa only [Pi.mul_apply,charFun_map_mul_comp mx,charFun_map_mul_comp my,mul_one] using
    congrFun (h.charFun_map_fun_add_eq_mul (mx.const_mul _) (my.const_mul _)) 1

private theorem mul_char_global {φ : ℝ → ℂ} (h0 : φ 0 = 1)
    (near : ∀ᶠ l in 𝓝 0, ∀ k, φ (k+l) = φ k * φ l) (k l : ℝ) : φ (k+l) = φ k * φ l := by
  obtain ⟨n, hn, hstep⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat l).eventually near)).exists
  let d := l / n
  have steps (m : ℕ) (r : ℝ) : φ (r + m*d) = φ r * (φ d)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hstep,ih,pow_succ,mul_assoc]
  have he : (n:ℝ)*d = l := by dsimp [d]; field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
  have powEq : φ l = (φ d)^n := by simpa [he,h0] using steps n 0
  simpa only [he,← powEq] using steps n k

/-- A probability whose characteristic function is multiplicative in additive
frequencies is concentrated on one point. -/
theorem aeConstant_id_of_charFun_mul (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmul : ∀ k l, charFun ν (k+l) = charFun ν k * charFun ν l) : AEConstant id ν := by
  let D (p : ℝ × ℝ) := p.1 + (-1) * p.2
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ (-1) * p.2) (ν.prod ν) :=
    indepFun_prod measurable_id (measurable_const.mul measurable_id)
  have law : (ν.prod ν).map D = dirac 0 := by
    apply Measure.ext_of_charFun; funext t
    have h := congrFun (hi.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)) t
    change charFun ((ν.prod ν).map D) t = charFun ((ν.prod ν).map Prod.fst) t *
      charFun ((ν.prod ν).map (fun p ↦ (-1) * p.2)) t at h
    rw [charFun_map_mul_comp (f := Prod.snd) measurable_snd.aemeasurable, measurePreserving_fst.map_eq,
      measurePreserving_snd.map_eq,neg_one_mul] at h
    rw [h,← hmul]; simp
  have hz : ∀ᵐ z ∂(ν.prod ν).map D, z = 0 := by rw [law]; simp
  have hzero := ae_of_ae_map (show AEMeasurable D (ν.prod ν) by dsimp [D]; fun_prop) hz
  obtain ⟨x,hx⟩ := (ae_ae_of_ae_prod hzero).exists
  refine ⟨x, ?_⟩
  filter_upwards [hx] with y hy
  change x + (-1)*y = 0 at hy; change y = x; linarith

/-- One-sided cancellation. Independence of `X` both from `Y` and from
`X+Y` already makes `X` deterministic (but need not make `Y` so). -/
theorem aeConstant_of_indep_add {X Y : Ω → ℝ} (mx : AEMeasurable X μ) (my : AEMeasurable Y μ)
    (hxy : IndepFun X Y μ) (hxs : IndepFun X (fun ω ↦ X ω + Y ω) μ) : AEConstant X μ := by
  have := isProbabilityMeasure_map mx
  have := isProbabilityMeasure_map my
  let φ := charFun (μ.map X)
  let ψ := charFun (μ.map Y)
  have near : ∀ᶠ l in 𝓝 0, ψ l ≠ 0 := continuous_charFun.continuousAt.eventually_ne (by simp)
  have H (k l : ℝ) : φ (k+l) * ψ l = φ k * (φ l * ψ l) := by
    have eqn : (fun ω ↦ (k+l)*X ω + l*Y ω) = (fun ω ↦ k*X ω + l*(X ω + Y ω)) := by funext ω; ring
    rw [← charFun_linear mx my hxy (k+l) l, eqn, charFun_linear (Y := fun ω ↦ X ω + Y ω) mx (mx.add my) hxs,
      congrFun (hxy.charFun_map_fun_add_eq_mul mx my) l]
    rfl
  have mult : ∀ k l, φ (k+l) = φ k * φ l := by
    apply mul_char_global (by simp [φ])
    filter_upwards [near] with l hl k
    exact mul_right_cancel₀ hl ((H k l).trans (mul_assoc ..).symm)
  obtain ⟨a,ha⟩ := aeConstant_id_of_charFun_mul (μ.map X) mult
  exact ⟨a,ae_of_ae_map mx ha⟩

/-- **Scalar projection lemma.** `U,V` independent; a non-axis reading is
independent of *each*, not necessarily of their joint sigma-algebra. -/
theorem aeConstant_of_three_independent {U V : Ω → ℝ} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (mU : AEMeasurable U μ) (mV : AEMeasurable V μ) (hUV : IndepFun U V μ)
    (hU : IndepFun U (fun ω ↦ s*U ω + t*V ω) μ) (hV : IndepFun V (fun ω ↦ s*U ω + t*V ω) μ) :
    AEConstant U μ ∧ AEConstant V μ := by
  let X := fun ω ↦ s*U ω
  let Y := fun ω ↦ t*V ω
  have mX : AEMeasurable X μ := mU.const_mul _
  have mY : AEMeasurable Y μ := mV.const_mul _
  have H : IndepFun X Y μ := hUV.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have H₁ : IndepFun X (fun ω ↦ X ω + Y ω) μ := hU.comp (measurable_const.mul measurable_id) measurable_id
  have H₂ : IndepFun Y (fun ω ↦ X ω + Y ω) μ := hV.comp (measurable_const.mul measurable_id) measurable_id
  obtain ⟨a,ha⟩ := aeConstant_of_indep_add mX mY H H₁
  obtain ⟨b,hb⟩ := aeConstant_of_indep_add mY mX H.symm (by simpa only [add_comm] using H₂)
  exact ⟨⟨a/s, ha.mono fun ω h ↦ (eq_div_iff hs).mpr ((mul_comm ..).trans h)⟩,
    ⟨b/t, hb.mono fun ω h ↦ (eq_div_iff ht).mpr ((mul_comm ..).trans h)⟩⟩

/-- True-row normal affinity: the four readings of the same coefficient
are `Y-vᵢX`. After fixing the row only the coefficient is random. -/
theorem aeConstant_of_row {Z : Fin 4 → Ω → ℝ} {v : Fin 4 → ℝ} (hv : Function.Injective v)
    (mZ : ∀ i, AEMeasurable (Z i) μ) {X Y : Ω → ℝ}
    (aff : ∀ i, ∀ᵐ ω ∂μ, Z i ω = Y ω - v i * X ω)
    (ind : ∀ i j, i < j → IndepFun (Z i) (Z j) μ) : ∀ i, AEConstant (Z i) μ := by
  let s i := (v 1-v i)/(v 1-v 0)
  let t i := (v i-v 0)/(v 1-v 0)
  have ne10 : v 1-v 0 ≠ 0 := sub_ne_zero.mpr (hv.ne (by decide))
  have rel (i : Fin 4) : ∀ᵐ ω ∂μ, Z i ω = s i * Z 0 ω + t i * Z 1 ω := by
    filter_upwards [aff i,aff 0,aff 1] with ω hi h₀ h₁
    rw [hi,h₀,h₁]; dsimp [s,t]; field_simp [ne10]; ring
  obtain ⟨⟨a,ha⟩,b,hb⟩ := aeConstant_of_three_independent (s := s 2) (t := t 2)
    (div_ne_zero (sub_ne_zero.mpr (hv.ne (by decide))) ne10)
    (div_ne_zero (sub_ne_zero.mpr (hv.ne (by decide))) ne10)
    (mZ 0) (mZ 1) (ind 0 1 (by decide))
    ((ind 0 2 (by decide)).congr .rfl (rel 2)) ((ind 1 2 (by decide)).congr .rfl (rel 2))
  intro i; exact ⟨s i*a+t i*b, by filter_upwards [rel i,ha,hb] with ω hi h₀ h₁; rwa [h₀,h₁] at hi⟩

end
end E101.FitLaw
