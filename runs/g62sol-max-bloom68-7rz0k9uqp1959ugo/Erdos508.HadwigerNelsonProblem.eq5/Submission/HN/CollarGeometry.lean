import Submission.HN.Core
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Topology.Separation.Connected

/-! # Complex plane geometry for radial collars -/

open Set Metric Filter Function Topology
open scoped Topology ComplexConjugate

namespace HN.Collar

noncomputable section

@[fun_prop] theorem continuous_coe_circle : Continuous ((↑) : Circle → ℂ) :=
  continuous_subtype_val

/-- Scalar radius in a unit direction, with the center at zero. -/
def polar (r : ℝ) (a : Circle) : ℂ := (r : ℂ) * (a : ℂ)

theorem continuous_polar {X : Type*} [TopologicalSpace X] {r : X → ℝ} {a : X → Circle}
    (hr : Continuous r) (ha : Continuous a) : Continuous (fun x => polar (r x) (a x)) :=
  (Complex.continuous_ofReal.comp hr).mul (continuous_coe_circle.comp ha)

@[simp] theorem norm_polar (r : ℝ) (a : Circle) : ‖polar r a‖ = |r| := by
  simp [polar, Circle.norm_coe]

@[simp] theorem polar_one (a : Circle) : polar 1 a = (a : ℂ) := by simp [polar]

/-- The direction of a nonzero point, with an arbitrary value at zero. -/
def direction (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)])⟩

theorem coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [direction, hz]

theorem polar_direction (z : ℂ) : polar ‖z‖ (direction z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [polar]
  · have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [polar, coe_direction hz]
    field_simp

@[simp] theorem direction_coe (a : Circle) : direction (a : ℂ) = a := by
  apply Circle.ext
  simp [coe_direction a.coe_ne_zero, a.norm_coe]

theorem direction_polar {r : ℝ} (hr : 0 < r) (a : Circle) : direction (polar r a) = a := by
  have hn : ‖polar r a‖ = r := by rw [norm_polar, abs_of_pos hr]
  have hz : polar r a ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  apply Circle.ext
  rw [coe_direction hz, hn, polar, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast hr.ne'

theorem continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt direction z := by
  change ContinuousAt (fun w => (direction w : {z : ℂ // z ∈ sphere 0 1})) z
  apply (IsInducing.subtypeVal.continuousAt_iff).mpr
  have hc : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
    continuousAt_id.div ((Complex.continuous_ofReal.comp continuous_norm).continuousAt)
      (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  have he : ∀ᶠ w in 𝓝 z, w ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hz
  exact hc.congr (he.mono (fun _ hw => (coe_direction hw).symm))

/-- The upper unit semicircle as a continuous function of its real coordinate. -/
def upperUnit (t : ℝ) : ℂ := ⟨t, Real.sqrt (1 - t ^ 2)⟩

@[fun_prop] theorem continuous_upperUnit : Continuous upperUnit := by
  have h : upperUnit = fun t : ℝ => (t : ℂ) + (√(1 - t ^ 2) : ℝ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp [upperUnit, Complex.mul_re, Complex.mul_im]
  rw [h]
  fun_prop

theorem normSq_upperUnit {t : ℝ} (ht : t ^ 2 ≤ 1) : Complex.normSq (upperUnit t) = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht)
  simp only [Complex.normSq_apply, upperUnit]
  linarith [sq t, sq (√(1 - t ^ 2))]

theorem norm_upperUnit {t : ℝ} (ht : t ^ 2 ≤ 1) : ‖upperUnit t‖ = 1 := by
  have h := normSq_upperUnit ht
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (upperUnit t)]

/-- The positive sixty-degree step. -/
def hex : Circle := Circle.exp (Real.pi / 3)

/-- The `j`th slot of the regular sixfold orbit. -/
def slot (j : ℕ) (a : Circle) : Circle := hex ^ j * a

@[fun_prop] theorem continuous_slot (j : ℕ) : Continuous (slot j) := continuous_const.mul continuous_id

theorem injective_slot (j : ℕ) : Injective (slot j) := fun _ _ h => mul_left_cancel h

@[simp] theorem slot_zero (a : Circle) : slot 0 a = a := by simp [slot]

theorem slot_succ (j : ℕ) (a : Circle) : slot (j + 1) a = hex * slot j a := by
  rw [slot, pow_succ', mul_assoc, slot]

theorem coe_hex : (hex : ℂ) = upperUnit (1 / 2) := by
  apply Complex.ext
  · rw [hex, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    rfl
  · rw [hex, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    change √3 / 2 = √(1 - (1 / 2 : ℝ) ^ 2)
    rw [show 1 - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

@[simp] theorem circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

theorem hex_cube : hex ^ 3 = -1 := by
  rw [hex, ← Circle.exp_natCast_mul, show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by norm_num; ring,
    circle_exp_pi]

theorem circle_dist_hex (a : Circle) : dist (a : ℂ) (hex * a : Circle) = 1 := by
  rw [dist_comm, dist_eq_norm, Circle.coe_mul,
    show (hex : ℂ) * (a : ℂ) - (a : ℂ) = ((hex : ℂ) - 1) * (a : ℂ) by ring,
    norm_mul, a.norm_coe, mul_one]
  have hs : Complex.normSq ((hex : ℂ) - 1) = 1 := by
    rw [Complex.normSq_sub, Complex.normSq_one, Circle.normSq_coe, coe_hex]
    simp [upperUnit]
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg ((hex : ℂ) - 1)]

theorem circle_finite_compl_dense {E : Set Circle} (hE : E.Finite) : Dense Eᶜ := by
  have : Nontrivial Circle := ⟨⟨-1, 1, by simpa using Circle.neg_ne_self (1 : Circle)⟩⟩
  intro a
  refine mem_closure_iff.mpr (fun U hU ha => ?_)
  have hV : IsOpen (U \ (E \ {a})) := hU.sdiff hE.sdiff.isClosed
  have haV : a ∈ U \ (E \ {a}) := ⟨ha, by simp⟩
  have h₁ : ∀ᶠ b in 𝓝[≠] a, b ∈ U \ (E \ {a}) := nhdsWithin_le_nhds (hV.mem_nhds haV)
  have h₂ : ∀ᶠ b in 𝓝[≠] a, b ∉ ({a} : Set Circle) := self_mem_nhdsWithin
  obtain ⟨b, hb, hb'⟩ := (h₁.and h₂).exists
  exact ⟨b, hb.1, fun he => hb.2 ⟨he, hb'⟩⟩

/-- In the plane two circles with distinct centers have at most two common points. -/
theorem two_centers {a b x y z : ℂ} (hab : a ≠ b) (hxy : x ≠ y)
    (hx : dist x a = 1 ∧ dist x b = 1) (hy : dist y a = 1 ∧ dist y b = 1)
    (hz : dist z a = 1 ∧ dist z b = 1) : z = x ∨ z = y :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℂ)
    Complex.finrank_real_complex hab hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2

theorem finite_two_centers {a b : ℂ} (hab : a ≠ b) :
    {x : ℂ | dist x a = 1 ∧ dist x b = 1}.Finite := by
  let S : Set ℂ := {x | dist x a = 1 ∧ dist x b = 1}
  change S.Finite
  by_cases hs : S.Subsingleton
  · exact hs.finite
  · obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hs
    exact (Set.finite_singleton y |>.insert x).subset
      (fun z hz => by simpa using two_centers hab hxy hx hy hz)

end
end HN.Collar
