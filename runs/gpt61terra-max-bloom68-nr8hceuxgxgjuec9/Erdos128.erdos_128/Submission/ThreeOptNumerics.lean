import Mathlib

/-!
# Numerics for the three-optimum deficit gap

This file checks only the real-arithmetic parts of the paper argument.  The
combinatorial bridge from graph hypotheses to the displayed numerical
hypotheses is **not** asserted here.  `Spec.lean` is neither imported nor used.
-/

namespace ThreeOptNumerics

/-- The rectangle polynomial is strictly positive throughout the exact range
used to eliminate a too-large double cell. -/
theorem rectangle_positive (q t : ℝ)
    (hq0 : (239 : ℝ) / 1000 ≤ q) (hq1 : q ≤ 1 / 2)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 11 / 500) :
    0 < (6 / 25 : ℝ) * (3 * q / 2 - 1 / 4 + t)
      - 3 * q^2 / 8 - 11 * t * q / 8
      - 3 * (1 / 2000 : ℝ) * q / 4 - 2 * (1 / 2000 : ℝ) := by
  have hcorner : 0 ≤ (q - (239 : ℝ)/1000) * ((959 : ℝ) - 1500*q) :=
    mul_nonneg (by linarith) (by linarith)
  have htmon : 0 ≤ ((11 : ℝ)/500 - t) * (11*q/8 - 6/25) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The final quadratic contradiction, stated after the graph-theoretic
reduction has supplied the single inequality `hkey`. -/
theorem final_contradiction (β x t ε : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/5)
    (ht0 : 0 ≤ t) (hε : ε ≤ 1/2000)
    (hkey : β * (4 + 6*x + 6*t) ≤
      x * (1/2 - x) + (1/2 - t) * (1/2 + t - x) / 4 + 2*ε) : False := by
  have hprod : 0 ≤ (β - (1 : ℝ)/50) * (4 + 6*x + 6*t) :=
    mul_nonneg (by linarith) (by linarith)
  have htprod : 0 ≤ t * (t - x + (12 : ℝ)/25) :=
    mul_nonneg ht0 (by linarith)
  have hsquare : 0 ≤ (x - (51 : ℝ)/400)^2 := sq_nonneg _
  nlinarith

/-- The geometric range on the least private-cell mass implies the range used
in the previous theorem. -/
theorem final_contradiction_geometric (β x t ε : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (hx0 : 0 ≤ x) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 11/500) (hmin : 3*x ≤ 1/2 + t)
    (hε : ε ≤ 1/2000)
    (hkey : β * (4 + 6*x + 6*t) ≤
      x * (1/2 - x) + (1/2 - t) * (1/2 + t - x) / 4 + 2*ε) : False := by
  apply final_contradiction β x t ε hβ hx0 ?_ ht0 hε hkey
  linarith


/-- The large-cell contradiction, given the scalar consequence of the
stationarity equations and triangle-freeness. -/
theorem overlap_upper_bound (β q t ε : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1/2000)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1/2 - 24*β + 4*ε)
    (hq1 : q ≤ 1/2)
    (hscalar : 12*β * (3*q/2 - 1/4 + t) ≤
      3*q^2/8 + 11*t*q/8 + 3*ε*q/4 + 2*ε) :
    q < 12*β - 2*ε := by
  by_contra hbad
  push Not at hbad
  have hq0 : (239 : ℝ)/1000 ≤ q := by linarith
  have htupper : t ≤ (11 : ℝ)/500 := by linarith
  have hrect := rectangle_positive q t hq0 hq1 ht0 htupper
  have hbr : 0 ≤ 3*q/2 - 1/4 + t := by linarith
  have hβprod : 0 ≤ (12*β - (6 : ℝ)/25) * (3*q/2 - 1/4 + t) :=
    mul_nonneg (by linarith) hbr
  have hεprod : 0 ≤ ((1 : ℝ)/2000 - ε) * (3*q/4 + 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Numerical conclusion from the complement-half estimate.  Here `δ` is
`1/2 - t - 24β + 4ε`.  The graph-theoretic proof supplies `hcost`. -/
theorem complement_estimate_forces_sparse (β x t ε δ : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (hx0 : 0 ≤ x)
    (ht0 : 0 ≤ t) (_ht1 : t ≤ 11/500) (hmin : 3*x ≤ 1/2+t)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1/2000)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 11/500)
    (hδeq : δ = 1/2 - t - 24*β + 4*ε)
    (hcost : β ≤ x * (1/2-x-12*β+2*ε)
      + ((1/2+t-x)/2+ε)*δ/2 + ε) : False := by
  have hx1 : x ≤ (1 : ℝ)/5 := by linarith
  have herr : 0 ≤ ε * (2 - (3/2+t+x+δ/2)) :=
    mul_nonneg hε0 (by linarith)
  have hkey : β * (4 + 6*x + 6*t) ≤
      x * (1/2 - x) + (1/2-t)*(1/2+t-x)/4 + 2*ε := by
    nlinarith
  exact final_contradiction β x t ε hβ hx0 hx1 ht0 hε1 hkey

/-- Pure arithmetic used in the nonuniform sharp-cover high-multiplier
exclusion.  Graph theory supplies `β ≤ p*u/(4*c)`, and the remaining bounds. -/
theorem nonuniform_high_multiplier_impossible (β u p c : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (hu0 : 0 ≤ u) (_hp0 : 0 ≤ p)
    (hc : 2 ≤ c) (hp : p ≤ 1/2 - 16*β) (hu : u ≤ 1/2 - 16*β)
    (ha : β ≤ p*u/(4*c)) : False := by
  have hp18 : p ≤ (9 : ℝ)/50 := by linarith
  have hu18 : u ≤ (9 : ℝ)/50 := by linarith
  have hprod : p*u ≤ ((9 : ℝ)/50)^2 := by
    calc
      p*u ≤ (9/50 : ℝ)*u := mul_le_mul_of_nonneg_right hp18 hu0
      _ ≤ (9/50 : ℝ)*(9/50) := mul_le_mul_of_nonneg_left hu18 (by norm_num)
      _ = ((9 : ℝ)/50)^2 := by ring
  have hcpos : (0 : ℝ) < 4*c := by linarith
  have hdiv : β*(4*c) ≤ p*u := (le_div_iff₀ hcpos).mp ha
  have hmult : β*8 ≤ β*(4*c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- Bounds on the three probabilities and triple overlap once the graph
argument supplies `16β ≤ θᵢ(1-2t)` for each action. -/
theorem nonuniform_probability_window (β t θ₁ θ₂ θ₃ : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (ht : 0 ≤ t)
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ₃ : 0 ≤ θ₃)
    (hsum : θ₁+θ₂+θ₃=1)
    (h₁ : 16*β ≤ θ₁*(1-2*t))
    (h₂ : 16*β ≤ θ₂*(1-2*t))
    (h₃ : 16*β ≤ θ₃*(1-2*t)) :
    t ≤ 1/50 ∧ (8/25 : ℝ) ≤ θ₁ ∧ θ₁ ≤ 9/25 ∧
    (8/25 : ℝ) ≤ θ₂ ∧ θ₂ ≤ 9/25 ∧
    (8/25 : ℝ) ≤ θ₃ ∧ θ₃ ≤ 9/25 := by
  have hmul₁ : 0 ≤ θ₁*t := mul_nonneg hθ₁ ht
  have hmul₂ : 0 ≤ θ₂*t := mul_nonneg hθ₂ ht
  have hmul₃ : 0 ≤ θ₃*t := mul_nonneg hθ₃ ht
  constructor
  · nlinarith
  · constructor
    · nlinarith
    · constructor
      · nlinarith
      · constructor
        · nlinarith
        · constructor
          · nlinarith
          · constructor <;> nlinarith

#print axioms rectangle_positive
#print axioms final_contradiction
#print axioms final_contradiction_geometric
#print axioms overlap_upper_bound
#print axioms complement_estimate_forces_sparse
#print axioms nonuniform_high_multiplier_impossible
#print axioms nonuniform_probability_window

end ThreeOptNumerics
