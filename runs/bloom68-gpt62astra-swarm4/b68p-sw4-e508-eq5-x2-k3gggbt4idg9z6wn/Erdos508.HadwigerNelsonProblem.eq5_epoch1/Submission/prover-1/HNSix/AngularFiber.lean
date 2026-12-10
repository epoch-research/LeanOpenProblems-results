import Mathlib

/-! The finite-fiber measure step and the rational moment-transfer algebra of TRACE.
The lift and circle change of variables remain separate geometric/analytic inputs. -/
namespace HNSix.AngularFiber
open MeasureTheory

abbrev Slots := Fin 3 → ℝ
noncomputable def dot (s a : Slots) : ℝ := s 0 * a 0 + s 1 * a 1 + s 2 * a 2

/-- Equal balanced fiber totals force all six values to coincide, using the
strictly positive off-diagonal coupling with entries `1/2-s_l`. -/
theorem balanced (s a d : Slots) (hs : s 0 + s 1 + s 2 = 1)
    (lt : ∀ i, s i < 1/2) (off : ∀ i j, i ≠ j → a i ≤ d j) :
    dot s a ≤ dot s d ∧ (dot s a = dot s d → ∀ i, a i = a 0 ∧ d i = a 0) := by
  let T (i j k : Fin 3) := (1/2-s k)*(d j-a i)
  have pos (i j k : Fin 3) (ne : i≠j) : 0 ≤ T i j k :=
    mul_nonneg (sub_nonneg.mpr (lt k).le) (sub_nonneg.mpr (off i j ne))
  have bal : dot s d - dot s a = T 0 1 2 + T 1 0 2 + T 0 2 1 + T 2 0 1 + T 1 2 0 + T 2 1 0 := by
    dsimp [T,dot]; linear_combination (d 0+d 1+d 2-a 0-a 1-a 2)*hs
  have h01 := pos 0 1 2 (by decide); have h10 := pos 1 0 2 (by decide)
  have h02 := pos 0 2 1 (by decide); have h20 := pos 2 0 1 (by decide)
  have h12 := pos 1 2 0 (by decide); have h21 := pos 2 1 0 (by decide)
  refine ⟨by linarith only [bal,h01,h10,h02,h20,h12,h21], ?_⟩
  intro eq
  have tight (i j k : Fin 3) (h : T i j k = 0) : d j = a i := by
    have := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (lt k).ne')
    exact sub_eq_zero.mp this
  have h i j k : T i j k = 0 → d j = a i := tight i j k
  have e01 := h 0 1 2 (by linarith only [eq,bal,h01,h10,h02,h20,h12,h21])
  have e10 := h 1 0 2 (by linarith only [eq,bal,h01,h10,h02,h20,h12,h21])
  have e02 := h 0 2 1 (by linarith only [eq,bal,h01,h10,h02,h20,h12,h21])
  have e20 := h 2 0 1 (by linarith only [eq,bal,h01,h10,h02,h20,h12,h21])
  have e12 := h 1 2 0 (by linarith only [eq,bal,h01,h10,h02,h20,h12,h21])
  have e21 := h 2 1 0 (by linarith only [eq,bal,h01,h10,h02,h20,h12,h21])
  intro i; fin_cases i <;> dsimp <;> constructor <;> linarith only [e01,e10,e02,e20,e12,e21]

/-- A probability coupling is not needed as a new formal measure: pass from the
pointwise nonnegative difference to equality by the two marginal integrals. -/
theorem ae_common {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s a d : Ω → Slots)
    (hs : ∀ᵐ b ∂μ, s b 0 + s b 1 + s b 2 = 1 ∧ (∀ i, s b i < 1/2) ∧
      (∀ i j, i≠j → a b i ≤ d b j))
    (ha : Integrable (fun b => dot (s b) (a b)) μ)
    (hd : Integrable (fun b => dot (s b) (d b)) μ)
    (he : ∫ b, dot (s b) (d b) ∂μ = ∫ b, dot (s b) (a b) ∂μ) :
    ∀ᵐ b ∂μ, ∀ i, a b i = a b 0 ∧ d b i = a b 0 := by
  have hn : 0 ≤ᵐ[μ] fun b => dot (s b) (d b) - dot (s b) (a b) := by
    filter_upwards [hs] with b hb using sub_nonneg.mpr (balanced _ _ _ hb.1 hb.2.1 hb.2.2).1
  have hi : ∫ b, (dot (s b) (d b) - dot (s b) (a b)) ∂μ = 0 := by
    rw [integral_sub hd ha, he, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hd.sub ha)).mp hi
  filter_upwards [hs,hz] with b hb heq
  exact (balanced _ _ _ hb.1 hb.2.1 hb.2.2).2 (sub_eq_zero.mp heq).symm

/-- Partial fractions at three distinct unit-circle roots. With `u+v+w=d`,
`uv+vw+wu=bd`, `uvw=b`, the right is exactly `1/(1-b*B(t))`. -/
theorem rational_moment (u v w d t : ℂ) (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (hu : 1-u*t≠0) (hv : 1-v*t≠0) (hw : 1-w*t≠0) :
    u*(u-d)/((u-v)*(u-w))/(1-u*t) + v*(v-d)/((v-u)*(v-w))/(1-v*t) +
      w*(w-d)/((w-u)*(w-v))/(1-w*t) = (1-d*t)/((1-u*t)*(1-v*t)*(1-w*t)) := by
  field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr huw, sub_ne_zero.mpr hvw,
    sub_ne_zero.mpr huv.symm, sub_ne_zero.mpr huw.symm, sub_ne_zero.mpr hvw.symm,hu,hv,hw]
  ring

#print axioms ae_common
#print axioms rational_moment
end HNSix.AngularFiber
