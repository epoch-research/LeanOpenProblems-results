import Submission.Proof.LineCommonElim

/-! # Physical unit bars and the generic reflected base

`Bar` is data at one real time. Its second equation is half the derivative of the
squared length. Coefficient conjugation in the symbolic test is *not* conjugation
of the indeterminate. Bivariate polynomials use position inside, velocity outside.
-/

namespace Audit104.VelocityReflect
noncomputable section
open Polynomial
open scoped ComplexConjugate

abbrev Plane := LineSweep.Bi
abbrev Bounded := LineSweep.BoxDeg
abbrev value := LineSweep.value
abbrev K := RatFunc ℂ
abbrev inc : ℂ[X] →+* K := algebraMap _ _
abbrev c : ℂ →+* K := RatFunc.C
abbrev cj : ℂ →+* ℂ := (starRingEnd ℂ)

def Bar (s a z v : ℂ) : Prop := ‖z - s‖ = 1 ∧ ((v - a) * conj (z - s)).re = 0

def Expands (a : ℂ → ℂ) (S : Finset ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < ((a x - a y) * conj (x - y)).re

/-- The two reflected coordinates of an actual physical bar. -/
theorem Bar.reflect {s a z v : ℂ} (h : Bar s a z v) : z - s ≠ 0 ∧
    conj z = conj s + 1 / (z-s) ∧ conj v = conj a - (v-a)/(z-s)^2 := by
  have hn : z-s ≠ 0 := fun e ↦ by simpa [e] using h.1
  have hm : (z-s)*conj (z-s) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.1]; norm_num
  have hd := Complex.add_conj ((v-a)*conj (z-s))
  rw [h.2] at hd
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    mul_zero, Complex.ofReal_zero] at hd
  have ec : conj (z-s) = 1 / (z-s) := (eq_div_iff hn).mpr (by rwa [mul_comm])
  refine ⟨hn, ?_, ?_⟩
  · rw [map_sub] at ec; linear_combination ec
  · rw [ec, map_sub] at hd
    field_simp [hn] at hd ⊢
    linear_combination hd

/-- Generic unit-circle coordinates. -/
def gap (s : ℂ) : K := RatFunc.X - c s
def mob (s : ℂ) : K := c (conj s) + (gap s)⁻¹
def slope (s : ℂ) : K := -(gap s ^ 2)⁻¹
def offset (s a : ℂ) : K := c (conj a) - slope s * c a

theorem gap_ne (s : ℂ) : gap s ≠ 0 := by
  simpa only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, gap, c] using
    RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero s)

theorem slope_ne (s : ℂ) : slope s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (gap_ne s)))

theorem transcendental_mob (s : ℂ) : Transcendental ℂ (mob s) := by
  intro h
  have h₁ : IsIntegral ℂ ((gap s)⁻¹) := by
    simpa only [mob, RatFunc.algebraMap_eq_C, add_sub_cancel_left, c] using h.isIntegral.sub (isIntegral_algebraMap (x := conj s))
  have h₂ : IsAlgebraic ℂ (gap s) := IsAlgebraic.inv_iff.mp h₁.isAlgebraic
  apply RatFunc.transcendental_X (K := ℂ)
  have h₃ := h₂.isIntegral.add (isIntegral_algebraMap (A := K) (x := s))
  simpa only [gap, RatFunc.algebraMap_eq_C, c, sub_add_cancel] using h₃.isAlgebraic

/-- Map a position polynomial to its coefficient-conjugate at `mob s`. -/
def reflectedBase (s : ℂ) : ℂ[X] →+* K :=
  (aeval (mob s)).toRingHom.comp (mapRingHom cj)

theorem reflectedBase_injective (s : ℂ) : Function.Injective (reflectedBase s) :=
  (transcendental_iff_injective.mp (transcendental_mob s)).comp (Polynomial.map_injective _ cj.injective)

@[simp] theorem reflectedBase_C (s u : ℂ) : reflectedBase s (C u) = c (conj u) := by
  simp [reflectedBase, cj, c]

/-- Coefficient conjugation followed by the Möbius substitution on rational functions. -/
def reflectRat (s : ℂ) : K →+* K := RatFunc.liftRingHom (reflectedBase s) (by
  intro p hp; apply mem_nonZeroDivisors_iff_ne_zero.mpr
  exact fun e ↦ mem_nonZeroDivisors_iff_ne_zero.mp hp
    (reflectedBase_injective s (e.trans (map_zero _).symm)))

@[simp] theorem reflectRat_inc (s : ℂ) (p : ℂ[X]) : reflectRat s (inc p) = reflectedBase s p :=
  RatFunc.liftRingHom_algebraMap ..

def affineV (s a : ℂ) : K[X] := C (slope s) * X + C (offset s a)

/-- Generic containment, over the position function field, with no choice of a root. -/
def Full (G : Plane) (s a : ℂ) : Prop :=
  G.map inc ∣ (G.map (reflectedBase s)).comp (affineV s a)

/-- The generic mean. In particular it need not be the velocity of *any* physical pin. -/
def mean (G : Plane) : K := inc (-G.nextCoeff) / inc (C (G.natDegree : ℂ) * G.leadingCoeff)

/-- The rational identity (3), not a statement at points where fractions have poles. -/
def MeanLaw (F : K) (s a : ℂ) : Prop :=
  reflectRat s F = c (conj a) - (F - c a) / gap s ^ 2

end
end Audit104.VelocityReflect
