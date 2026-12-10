import FormalConjecturesUtil

/-!
# Integral elimination of the three Gram quadratic coefficients

The first (unconjugated) pair of slots is `(du+ev,dv-eu)` and the second
(conjugated) pair is `(du-ev,dv+eu)`. In particular the mixed coefficient has
positive sign. All the identities are in an additive commutative group; in
particular they apply on the circle without choosing representatives or
cancelling a nonzero integer scalar.
-/

namespace E773.GramElim

/-- The common radial, difference, and mixed integer coefficients, respectively. -/
def quadD (d e : ℤ) : ℤ := d ^ 2 + e ^ 2
def quadU (d e : ℤ) : ℤ := d ^ 2 - e ^ 2
def quadV (d e : ℤ) : ℤ := 2 * d * e

/-- Multiplier of the input denominator in the common-denominator conclusion. -/
def quadScale (d e : ℤ) : ℤ := 2 * quadV d e * quadU d e * quadD d e

/-- Multiplier of the input residual at the common denominator. -/
def quadCost (d e : ℤ) : ℤ := (quadU d e + 2 * quadV d e) * quadD d e

section Algebra
variable {G : Type*} [AddCommGroup G]

def quadA (d e : ℤ) (Δ Δ' h : G) : G := quadD d e • h + d ^ 2 • (Δ - Δ')
def quadB (d e : ℤ) (Δ Δ' : G) : G := quadV d e • (Δ + Δ')
def quadC (d e : ℤ) (Δ Δ' h : G) : G := quadD d e • h + e ^ 2 • (Δ - Δ')

/-- Coefficients of the radial-difference expression. -/
theorem quad_phase_expand (d e u v : ℤ) (Δ Δ' h : G) :
    (quadD d e * (u ^ 2 + v ^ 2)) • h + (d*u + e*v)^2 • Δ - (d*u - e*v)^2 • Δ' =
      u ^ 2 • quadA d e Δ Δ' h + (u*v) • quadB d e Δ Δ' + v ^ 2 • quadC d e Δ Δ' h := by
  unfold quadA quadB quadC quadD quadV
  module

/-- Direct ordered-slot version, with `Δ = a-b`, `Δ' = a'-b'`, `h = b-b'`. -/
theorem quad_slots_expand (d e u v : ℤ) (a b a' b' : G) :
    (d*u + e*v)^2 • a + (d*v - e*u)^2 • b - ((d*u - e*v)^2 • a' + (d*v + e*u)^2 • b') =
      u ^ 2 • quadA d e (a-b) (a'-b') (b-b') + (u*v) • quadB d e (a-b) (a'-b') +
        v ^ 2 • quadC d e (a-b) (a'-b') (b-b') := by
  unfold quadA quadB quadC quadD quadV
  module

/-- Clearing the `Δ` row of the adjugate; no division in `G`. -/
theorem quad_delta_id (q d e : ℤ) (Δ Δ' h : G) :
    (q * (2 * quadV d e * quadU d e)) • Δ =
      quadU d e • (q • quadB d e Δ Δ') +
      quadV d e • (q • quadA d e Δ Δ' h - q • quadC d e Δ Δ' h) := by
  unfold quadA quadB quadC quadV quadU
  module

/-- Clearing the `Δ'` row of the adjugate, with the same denominator as `Δ`. -/
theorem quad_delta'_id (q d e : ℤ) (Δ Δ' h : G) :
    (q * (2 * quadV d e * quadU d e)) • Δ' =
      quadU d e • (q • quadB d e Δ Δ') -
      quadV d e • (q • quadA d e Δ Δ' h - q • quadC d e Δ Δ' h) := by
  unfold quadA quadB quadC quadV quadU
  module

/-- Clearing the radial row of the adjugate. -/
theorem quad_radial_id (q d e : ℤ) (Δ Δ' h : G) :
    (q * (quadU d e * quadD d e)) • h =
      d ^ 2 • (q • quadC d e Δ Δ' h) - e ^ 2 • (q • quadA d e Δ Δ' h) := by
  unfold quadA quadC quadU quadD
  module

end Algebra

/-- `D,U,V` are positive, with `U,V ≤ D`; integrality even gives `2 ≤ U`. -/
theorem quad_sizes {d e : ℤ} (he : 0 < e) (hed : e < d) :
    0 < quadD d e ∧ 2 ≤ quadU d e ∧ 0 < quadV d e ∧
      quadU d e ≤ quadD d e ∧ quadV d e ≤ quadD d e := by
  have hd : 0 < d := he.trans hed
  have hdiff : 1 ≤ d - e := by omega
  have hsum : 2 ≤ d + e := by omega
  unfold quadD quadU quadV
  refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
  · calc
      (2 : ℤ) = 1 * 2 := by norm_num
      _ ≤ (d-e) * (d+e) := mul_le_mul hdiff hsum (by norm_num) (by omega)
      _ = _ := by ring
  · nlinarith [sq_nonneg e]
  · nlinarith [sq_nonneg (d-e)]

/-- Both multipliers for the separate denominators are at most `D²`. -/
theorem quad_split_scales_le {d e : ℤ} (he : 0 < e) (hed : e < d) :
    2 * quadV d e * quadU d e ≤ (quadD d e)^2 ∧ quadU d e * quadD d e ≤ (quadD d e)^2 := by
  obtain ⟨hD, _, _, hUD, _⟩ := quad_sizes he hed
  constructor
  · have h : (quadU d e)^2 + (quadV d e)^2 = (quadD d e)^2 := by
      unfold quadU quadV quadD
      ring
    nlinarith [sq_nonneg (quadU d e - quadV d e)]
  · simpa only [pow_two] using mul_le_mul_of_nonneg_right hUD hD.le

/-- Size, residual and normalized-residual bounds for the common multiplier. -/
theorem quad_factors {d e : ℤ} (he : 0 < e) (hed : e < d) :
    0 < quadScale d e ∧ quadScale d e ≤ (quadD d e)^3 ∧
    quadCost d e ≤ 3 * (quadD d e)^2 ∧ quadCost d e ≤ quadScale d e := by
  obtain ⟨hD, hU, hV, hUD, hVD⟩ := quad_sizes he hed
  have hU0 : 0 < quadU d e := by omega
  have hV1 : 1 ≤ quadV d e := hV
  unfold quadScale quadCost
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · simpa only [pow_succ] using mul_le_mul_of_nonneg_right (quad_split_scales_le he hed).1 hD.le
  · calc
      _ ≤ (3 * quadD d e) * quadD d e := mul_le_mul_of_nonneg_right (by omega) hD.le
      _ = _ := by ring
  · apply mul_le_mul_of_nonneg_right _ hD.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) hV.le, mul_nonneg hU0.le (sub_nonneg.mpr hV1)]

section Bounds
variable {G : Type*} [SeminormedAddCommGroup G]

private theorem zsmul_bound {k : ℤ} (hk : 0 ≤ k) {x : G} {F : ℝ} (hx : ‖x‖ ≤ F) :
    ‖k • x‖ ≤ (k : ℝ) * F := by
  have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ‖k‖ * ‖x‖ := norm_zsmul_le _ _
    _ = (k : ℝ) * ‖x‖ := by rw [Int.norm_eq_abs, abs_of_nonneg hk']
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hk'

/-- Sharper separate denominators `q·2VU`, `q·UD`, both at most `q·D²` for `q>0`. -/
theorem quad_split_residuals {d e q : ℤ} {Δ Δ' h : G} {E : ℝ} (he : 0 < e) (hed : e < d)
    (hA : ‖q • quadA d e Δ Δ' h‖ ≤ E) (hB : ‖q • quadB d e Δ Δ'‖ ≤ E)
    (hC : ‖q • quadC d e Δ Δ' h‖ ≤ E) :
    ‖(q * (2 * quadV d e * quadU d e)) • Δ‖ ≤ ((quadU d e + 2 * quadV d e : ℤ) : ℝ) * E ∧
    ‖(q * (2 * quadV d e * quadU d e)) • Δ'‖ ≤ ((quadU d e + 2 * quadV d e : ℤ) : ℝ) * E ∧
    ‖(q * (quadU d e * quadD d e)) • h‖ ≤ (quadD d e : ℝ) * E := by
  obtain ⟨_, hU, hV, _, _⟩ := quad_sizes he hed
  have hAC : ‖q • quadA d e Δ Δ' h - q • quadC d e Δ Δ' h‖ ≤ 2 * E :=
    (norm_sub_le _ _).trans (by linarith)
  have hsum := add_le_add (zsmul_bound (by omega : 0 ≤ quadU d e) hB) (zsmul_bound hV.le hAC)
  have heq : (quadU d e : ℝ) * E + (quadV d e : ℝ) * (2 * E) =
      ((quadU d e + 2 * quadV d e : ℤ) : ℝ) * E := by push_cast; ring
  rw [heq] at hsum
  rw [quad_delta_id q d e Δ Δ' h, quad_delta'_id q d e Δ Δ' h, quad_radial_id q d e Δ Δ' h]
  refine ⟨(norm_add_le _ _).trans hsum, (norm_sub_le _ _).trans hsum, ?_⟩
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (zsmul_bound (sq_nonneg d) hC) (zsmul_bound (sq_nonneg e) hA)
    _ = (quadD d e : ℝ) * E := by push_cast [quadD]; ring

/-- Explicit common denominator `q·2VUD`, with common residual `D(U+2V)·E`. -/
theorem quad_common_residuals {d e q : ℤ} {Δ Δ' h : G} {E : ℝ} (he : 0 < e) (hed : e < d)
    (hA : ‖q • quadA d e Δ Δ' h‖ ≤ E) (hB : ‖q • quadB d e Δ Δ'‖ ≤ E)
    (hC : ‖q • quadC d e Δ Δ' h‖ ≤ E) :
    ‖(q * quadScale d e) • Δ‖ ≤ (quadCost d e : ℝ) * E ∧
    ‖(q * quadScale d e) • Δ'‖ ≤ (quadCost d e : ℝ) * E ∧
    ‖(q * quadScale d e) • h‖ ≤ (quadCost d e : ℝ) * E := by
  obtain ⟨hD, hU, hV, _, _⟩ := quad_sizes he hed
  have hE : 0 ≤ E := (norm_nonneg _).trans hA
  obtain ⟨hΔ, hΔ', hh⟩ := quad_split_residuals he hed hA hB hC
  have clearD (x : G) : (q * quadScale d e) • x = quadD d e • ((q * (2 * quadV d e * quadU d e)) • x) := by
    unfold quadScale
    module
  have clearV : (q * quadScale d e) • h = (2 * quadV d e) • ((q * (quadU d e * quadD d e)) • h) := by
    unfold quadScale
    module
  have costD : (quadD d e : ℝ) * (((quadU d e + 2 * quadV d e : ℤ) : ℝ) * E) =
        (quadCost d e : ℝ) * E := by unfold quadCost; push_cast; ring
  rw [clearD Δ, clearD Δ', clearV]
  refine ⟨(zsmul_bound hD.le hΔ).trans_eq costD, (zsmul_bound hD.le hΔ').trans_eq costD, ?_⟩
  calc
    _ ≤ ((2 * quadV d e : ℤ) : ℝ) * ((quadD d e : ℝ) * E) := zsmul_bound (by positivity) hh
    _ = (((2 * quadV d e) * quadD d e : ℤ) : ℝ) * E := by push_cast; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast (mul_le_mul_of_nonneg_right (by omega : 2 * quadV d e ≤ quadU d e + 2 * quadV d e) hD.le)

/-- Existential API with simple polynomials: `r ≤ qD³` and residuals `≤ 3D²E`. -/
theorem quad_common_exists {d e q : ℤ} {Δ Δ' h : G} {E : ℝ} (hq : 0 < q) (he : 0 < e)
    (hed : e < d) (hA : ‖q • quadA d e Δ Δ' h‖ ≤ E) (hB : ‖q • quadB d e Δ Δ'‖ ≤ E)
    (hC : ‖q • quadC d e Δ Δ' h‖ ≤ E) :
    ∃ r : ℤ, 0 < r ∧ r ≤ q * (quadD d e)^3 ∧
      ‖r • Δ‖ ≤ 3 * (quadD d e : ℝ)^2 * E ∧ ‖r • Δ'‖ ≤ 3 * (quadD d e : ℝ)^2 * E ∧
      ‖r • h‖ ≤ 3 * (quadD d e : ℝ)^2 * E := by
  obtain ⟨hS, hSle, hCle, _⟩ := quad_factors he hed
  obtain ⟨a, b, c⟩ := quad_common_residuals he hed hA hB hC
  have hbound : (quadCost d e : ℝ) * E ≤ 3 * (quadD d e : ℝ)^2 * E :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hCle) ((norm_nonneg _).trans hA)
  exact ⟨q * quadScale d e, mul_pos hq hS, mul_le_mul_of_nonneg_left hSle hq.le,
    a.trans hbound, b.trans hbound, c.trans hbound⟩

/-- If the input bounds are `q·ε` (the lift-normalized convention), clearing
these coefficients has **no loss in ε**: the output bounds are `r·ε`. -/
theorem quad_common_normalized {d e q : ℤ} {Δ Δ' h : G} {ε : ℝ} (hq : 0 < q) (he : 0 < e)
    (hed : e < d) (hA : ‖q • quadA d e Δ Δ' h‖ ≤ (q : ℝ) * ε)
    (hB : ‖q • quadB d e Δ Δ'‖ ≤ (q : ℝ) * ε) (hC : ‖q • quadC d e Δ Δ' h‖ ≤ (q : ℝ) * ε) :
    ∃ r : ℤ, 0 < r ∧ r ≤ q * (quadD d e)^3 ∧
      ‖r • Δ‖ ≤ (r : ℝ) * ε ∧ ‖r • Δ'‖ ≤ (r : ℝ) * ε ∧ ‖r • h‖ ≤ (r : ℝ) * ε := by
  obtain ⟨hS, hSle, _, hCS⟩ := quad_factors he hed
  obtain ⟨a, b, c⟩ := quad_common_residuals he hed hA hB hC
  have hb : (quadCost d e : ℝ) * ((q : ℝ) * ε) ≤ ((q * quadScale d e : ℤ) : ℝ) * ε := calc
    _ ≤ (quadScale d e : ℝ) * ((q : ℝ) * ε) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCS) ((norm_nonneg _).trans hA)
    _ = _ := by push_cast; ring
  exact ⟨q * quadScale d e, mul_pos hq hS, mul_le_mul_of_nonneg_left hSle hq.le,
    a.trans hb, b.trans hb, c.trans hb⟩

end Bounds
end E773.GramElim
