import Mathlib

/-!
# Scalar inequalities for a nonuniform sharp three-optimum cover

This file checks real algebra ONLY.  The graph-theoretic derivation of its
hypotheses, and the existence of any three-cover, are not asserted here.
It does not import or change the conjecture's Spec.lean.
-/

namespace NonuniformSharpNumerics

/-- Private-cell deficit decomposition for an arbitrary three-action law.
The graph argument supplies nonnegative `eᵢ` and their sum. -/
theorem private_deficit_algebra (r bar τ e₁ e₂ e₃ : ℝ)
    (hτ : τ = (bar-r)/2)
    (hsum : e₁+e₂+e₃ = bar-3*τ)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) :
    0 ≤ 3*r-bar ∧ τ = r-(3*r-bar)/2 ∧
    e₁+e₂+e₃ = (3*r-bar)/2 ∧
    e₁ ≤ (3*r-bar)/2 ∧ e₂ ≤ (3*r-bar)/2 ∧ e₃ ≤ (3*r-bar)/2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A graph-free algebraic form of the near-sharp stationary inequality on a
`Yᵢ` cell.  The letters `p*`, `y*`, and `t` denote nonnegative neighborhood
masses; `b` is the outside KKT multiplier of action `i`. -/
theorem stationary_field_inequality
    (si sj sk r Δ ε b t pi pj pk yi yj yk : ℝ)
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hsk : 0 ≤ sk)
    (hpj : 0 ≤ pj) (hpk : 0 ≤ pk)
    (hsum : si+sj+sk=1) (_hΔ : 0 ≤ Δ)
    (hε : 0 ≤ ε) (_hεu : ε ≤ Δ/2)
    (hbi : si*b = r-Δ/2+ε)
    (hstat : sj*(t+pj+yi+yk)+sk*(t+pk+yi+yj) = r-ε)
    (hout : b ≤ t+pi+yj+yk) :
    si*pi ≥ (1-si)*yi+(sk-si)*yj+(sj-si)*yk+(1-2*si)*t-Δ/2 := by
  have houtprod : 0 ≤ si*(t+pi+yj+yk-b) := mul_nonneg hsi (by linarith)
  have hsjprod : 0 ≤ sj*pj := mul_nonneg hsj hpj
  have hskprod : 0 ≤ sk*pk := mul_nonneg hsk hpk
  have hsum2 : sj+sk=1-si := by linarith
  have hsumyi := congrArg (fun z : ℝ => z*yi) hsum2
  have hsumt := congrArg (fun z : ℝ => z*t) hsum2
  nlinarith

/-- Private-cell errors remain small even if the three-action law is only
approximately stationary and `3*r-bar` has either sign. -/
theorem approximate_private_error_bounds (r bar τ ρ e₁ e₂ e₃ : ℝ)
    (hτ : τ=(bar-r)/2) (_hρ : 0 ≤ ρ)
    (hsum : e₁+e₂+e₃=bar-3*τ)
    (he₁ : -ρ ≤ e₁) (he₂ : -ρ ≤ e₂) (he₃ : -ρ ≤ e₃) :
    e₁ ≤ |3*r-bar|/2+2*ρ ∧ e₂ ≤ |3*r-bar|/2+2*ρ ∧
    e₃ ≤ |3*r-bar|/2+2*ρ := by
  have habs : 3*r-bar ≤ |3*r-bar| := le_abs_self _
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Uniform private degree bound used in the approximate compactness step. -/
theorem approximate_private_degree_bound (θ q ε err Δ ρ : ℝ)
    (hθ : (1 : ℝ)/10 ≤ θ) (hq : 0 ≤ q)
    (he : ε ≤ |Δ|/2+2*ρ) (herr : -ρ ≤ err)
    (hrel : θ*q=ε-err) : q ≤ 5*|Δ|+30*ρ := by
  have hmul : 0 ≤ (θ-(1 : ℝ)/10)*q := mul_nonneg (by linarith) hq
  nlinarith

/-- Approximate counterpart of `stationary_field_inequality`; `err` is the
stationarity residual on a double cell. -/
theorem approximate_stationary_field_inequality
    (si sj sk r Δ ρ ε err b t pi pj pk yi yj yk : ℝ)
    (hsi : 0 ≤ si) (hsj : 0 ≤ sj) (hsk : 0 ≤ sk)
    (hpj : 0 ≤ pj) (hpk : 0 ≤ pk)
    (hsum : si+sj+sk=1) (hε : -ρ ≤ ε) (herr : -ρ ≤ err)
    (hbi : si*b = r-Δ/2+ε)
    (hstat : sj*(t+pj+yi+yk)+sk*(t+pk+yi+yj) = r-ε-err)
    (hout : b ≤ t+pi+yj+yk) :
    si*pi ≥ (1-si)*yi+(sk-si)*yj+(sj-si)*yk+(1-2*si)*t
      -(|Δ|/2+3*ρ) := by
  have houtprod : 0 ≤ si*(t+pi+yj+yk-b) := mul_nonneg hsi (by linarith)
  have hsjprod : 0 ≤ sj*pj := mul_nonneg hsj hpj
  have hskprod : 0 ≤ sk*pk := mul_nonneg hsk hpk
  have hsum2 : sj+sk=1-si := by linarith
  have hsumyi := congrArg (fun z : ℝ => z*yi) hsum2
  have hsumt := congrArg (fun z : ℝ => z*t) hsum2
  have habs : Δ ≤ |Δ| := le_abs_self _
  nlinarith

/-- The lower-endpoint auxiliary polynomial after eliminating a denominator. -/
noncomputable def H (m s : ℝ) : ℝ :=
  4*m^3*s + 8*m^2*s^2 - 14*m^2*s - 12*m^2/25
    + 4*m*s^3 - 14*m*s^2 + 62*m*s/5 - 4*m/25
    + 48*s^2/25 - 48*s/25

/-- Cubic on the boundary `s=1-2m`. -/
def q (m : ℝ) : ℝ := 20*m^3 + 20*m^2 - 21*m + 4

/-- Positive polynomial governing the lower end of the interval for a
large double-cell mass. -/
def B (m s L : ℝ) : ℝ :=
  -14*L*m^2 - 5*L*m*s + 12*L*m + 6*L*s^2 - 6*L*s
  + 4*m^2*s + 8*m*s^2 - 14*m*s + 4*m + 4*s^3
  - 14*s^2 + 14*s - 4

/-- The convex quadratic in a double-cell mass. -/
noncomputable def F (m s L u : ℝ) : ℝ :=
  u * (s*(u+(1-L)/2) + 2*(s-m)*(L-1/2-u))
  - (m*L/4)*(4*u-1+s)

/-- A simple exact secant certificate for the boundary cubic. -/
theorem q_negative (m : ℝ)
    (hm0 : (8 : ℝ)/25 ≤ m) (hm1 : m ≤ 1/3) : q m < 0 := by
  have hprod : 0 ≤ (m - (8 : ℝ)/25) * (1/3-m) * (4*(75*m+124)/1125) := by
    apply mul_nonneg
    · exact mul_nonneg (by linarith) (by linarith)
    · linarith
  unfold q
  nlinarith

/-- The auxiliary polynomial is positive on the entire triangular range. -/
theorem H_positive (m s : ℝ)
    (hm0 : (8 : ℝ)/25 ≤ m) (hm1 : m ≤ 1/3)
    (hsm : m ≤ s) (hs1 : s ≤ 1-2*m) : 0 < H m s := by
  have hmpos : 0 < m := by linarith
  have hw : 0 ≤ 1-3*m := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hsupper : s ≤ (9 : ℝ)/25 := by linarith
  have hma : 0 ≤ m*(1/3-m) := mul_nonneg (le_of_lt hmpos) (by linarith)
  have hms : 0 ≤ m*((9 : ℝ)/25-s) := mul_nonneg (le_of_lt hmpos) (by linarith)
  have ha1 : 0 < 2-5*m := by linarith
  have ha2 : 0 < -(40*m^2-54*m+13) := by nlinarith [hma]
  have hHa : 0 < H m m := by
    have hfac : H m m = (2*m/25)*(2-5*m)*(-(40*m^2-54*m+13)) := by
      unfold H
      ring
    rw [hfac]
    exact mul_pos (mul_pos (by positivity) ha1) ha2
  have hq := q_negative m hm0 hm1
  have hHb : 0 < H m (1-2*m) := by
    have hfac : H m (1-2*m) = (2*m/5)*(-q m) := by
      unfold H q
      ring
    rw [hfac]
    exact mul_pos (by positivity) (by linarith)
  have hV : 0 < -(50*m^2+50*m*s-125*m+24) := by nlinarith [hma,hms]
  have hk : 0 ≤ (2/25 : ℝ)*((1-3*m)*(-(50*m^2+50*m*s-125*m+24))) := by
    positivity
  have hd : 0 ≤ s-m := by linarith
  have he : 0 ≤ 1-2*m-s := by linarith
  by_cases hEq : s = 1-2*m
  · rw [hEq]
    exact hHb
  have hepos : 0 < 1-2*m-s := by
    have hlt : s < 1-2*m := lt_of_le_of_ne hs1 hEq
    linarith
  have hweighted : 0 < (1-2*m-s)*H m m + (s-m)*H m (1-2*m) :=
    add_pos_of_pos_of_nonneg (mul_pos hepos hHa) (mul_nonneg hd (le_of_lt hHb))
  have hterm : 0 ≤ (s-m)*(1-2*m-s)*
      ((2/25 : ℝ)*((1-3*m)*(-(50*m^2+50*m*s-125*m+24)))) :=
    mul_nonneg (mul_nonneg hd he) hk
  have hid : (1-3*m)*H m s =
      (1-2*m-s)*H m m + (s-m)*H m (1-2*m)
      + (s-m)*(1-2*m-s)*
        ((2/25 : ℝ)*((1-3*m)*(-(50*m^2+50*m*s-125*m+24)))) := by
    unfold H
    ring
  have hprodpos : 0 < (1-3*m)*H m s := by linarith
  by_contra hbad
  have hnon : 0 ≤ (1-3*m)*(-H m s) := mul_nonneg hw (by linarith)
  nlinarith

/-- Positivity of the lower-endpoint polynomial, using `m*L ≥ 8/25`. -/
theorem B_positive (m s L : ℝ)
    (hm0 : (8 : ℝ)/25 ≤ m) (hm1 : m ≤ 1/3)
    (hsm : m ≤ s) (hs1 : s ≤ 1-2*m)
    (hml : (8 : ℝ)/25 ≤ m*L) : 0 < B m s L := by
  have hmpos : 0 < m := by linarith
  have hsupper : s ≤ (9 : ℝ)/25 := by linarith
  have hfac1 : s-2*m < 0 := by linarith
  have hfac2 : 7*m+6*s-6 < 0 := by linarith
  have hprod : 0 ≤ (m*L-(8 : ℝ)/25) * ((s-2*m)*(7*m+6*s-6)) :=
    mul_nonneg (by linarith) (le_of_lt (mul_pos_of_neg_of_neg hfac1 hfac2))
  have hid : m*B m s L = H m s +
      (m*L-(8 : ℝ)/25)*((s-2*m)*(7*m+6*s-6)) := by
    unfold B H
    ring
  have hH := H_positive m s hm0 hm1 hsm hs1
  have hmb : 0 < m*B m s L := by linarith
  by_contra hbad
  have hnon : 0 ≤ m*(-B m s L) := mul_nonneg (le_of_lt hmpos) (by linarith)
  nlinarith

/-- The lower endpoint of the quadratic is strictly negative. -/
theorem lower_endpoint_negative (m s L : ℝ)
    (hm0 : (8 : ℝ)/25 ≤ m) (hm1 : m ≤ 1/3)
    (hsm : m ≤ s) (hs1 : s ≤ 1-2*m)
    (hL0 : (24 : ℝ)/25 ≤ L) (hml : (8 : ℝ)/25 ≤ m*L) :
    F m s L (m*L/(4*(1-s-m))) < 0 := by
  have hmpos : 0 < m := by linarith
  have hLpos : 0 < L := by linarith
  have hDpos : 0 < 1-s-m := by linarith
  have hDne : 1-s-m ≠ 0 := ne_of_gt hDpos
  have hB := B_positive m s L hm0 hm1 hsm hs1 hml
  have hP : 0 < L*m*B m s L := mul_pos (mul_pos hLpos hmpos) hB
  have hid : (16*(1-s-m)^2)*F m s L (m*L/(4*(1-s-m))) = -L*m*B m s L := by
    unfold F B
    field_simp
    all_goals ring
  by_contra hbad
  have hnon : 0 ≤ (16*(1-s-m)^2)*F m s L (m*L/(4*(1-s-m))) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- The upper endpoint of the quadratic is strictly negative. -/
theorem upper_endpoint_negative (m s L : ℝ)
    (hm0 : (8 : ℝ)/25 ≤ m) (_hm1 : m ≤ 1/3)
    (hsm : m ≤ s) (hs1 : s ≤ 1-2*m)
    (hL0 : (24 : ℝ)/25 ≤ L) (hL1 : L ≤ 1) :
    F m s L (L-1/2) < 0 := by
  have hmpos : 0 < m := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hsupper : s ≤ (9 : ℝ)/25 := by linarith
  have hlo : (8 : ℝ)/25 * (29/25) ≤ m*(4*L+s-3) :=
    mul_le_mul hm0 (by linarith) (by norm_num) (by linarith)
  have hhi : s*(2*L-1) ≤ (9 : ℝ)/25 * 1 :=
    mul_le_mul hsupper (by linarith) (by linarith) (by norm_num)
  have hbr : 0 < m*(4*L+s-3)-s*(2*L-1) := by nlinarith
  have hmul : 0 < L*(m*(4*L+s-3)-s*(2*L-1)) :=
    mul_pos (by linarith) hbr
  have hid : F m s L (L-1/2) =
      -(L/4)*(m*(4*L+s-3)-s*(2*L-1)) := by
    unfold F
    ring
  nlinarith

/-- A large double cell contradicts the scalar constraints derived from the
stationary fields and weighted triangle-freeness. -/
theorem no_large_cell (m s L u : ℝ)
    (hm0 : (8 : ℝ)/25 ≤ m) (hm1 : m ≤ 1/3)
    (hsm : m ≤ s) (hs1 : s ≤ 1-2*m)
    (hL0 : (24 : ℝ)/25 ≤ L) (hL1 : L ≤ 1)
    (hml : (8 : ℝ)/25 ≤ m*L)
    (hu1 : u ≤ L-1/2)
    (hulower : m*L/4 ≤ u*(1-s-m))
    (hF : 0 ≤ F m s L u) : False := by
  let v := m*L/(4*(1-s-m))
  let U := L-1/2
  have hDpos : 0 < 4*(1-s-m) := by linarith
  have hvu : v ≤ u := by
    dsimp [v]
    apply (div_le_iff₀ hDpos).mpr
    nlinarith
  have huU : u ≤ U := by simpa [U] using hu1
  have hvneg : F m s L v < 0 := by
    simpa [v] using lower_endpoint_negative m s L hm0 hm1 hsm hs1 hL0 hml
  have hUneg : F m s L U < 0 := by
    simpa [U] using upper_endpoint_negative m s L hm0 hm1 hsm hs1 hL0 hL1
  by_cases hEq : u = U
  · rw [hEq] at hF
    linarith
  have hUpper : 0 < U-u := by
    have hlt : u < U := lt_of_le_of_ne huU hEq
    linarith
  have hLower : 0 ≤ u-v := by linarith
  have hWidth : 0 ≤ U-v := by linarith
  have hconvex : 0 ≤ 2*m-s := by linarith
  have hweighted : 0 < (U-u)*(-F m s L v)+(u-v)*(-F m s L U) :=
    add_pos_of_pos_of_nonneg (mul_pos hUpper (by linarith))
      (mul_nonneg hLower (by linarith))
  have hquad : 0 ≤ (2*m-s)*(U-v)*(u-v)*(U-u) := by positivity
  have hmain : 0 ≤ (U-v)*F m s L u := mul_nonneg hWidth hF
  have hid : (U-v)*F m s L u = (U-u)*F m s L v+(u-v)*F m s L U
      -(2*m-s)*(U-v)*(u-v)*(U-u) := by
    unfold F
    ring
  linarith

/-- Final exact numerical contradiction after summing all three global
complementary-half estimates. -/
theorem aggregate_contradiction (β t p₁ p₂ p₃ A : ℝ)
    (hβ : (1 : ℝ)/50 ≤ β) (ht : 0 ≤ t)
    (hsum : p₁+p₂+p₃ = 1/2+t) (hp₁ : p₁ ≤ 1/4+t/2)
    (hA : A ≤ (2/125)*p₁+(3/250)*(p₂+p₃))
    (hcost : 3*β ≤ A + (1/2-35/153)*(p₁+p₂+p₃) - (p₁^2+p₂^2+p₃^2)) : False := by
  have hsq₁ : 0 ≤ (p₁-p₂)^2 := sq_nonneg _
  have hsq₂ : 0 ≤ (p₁-p₃)^2 := sq_nonneg _
  have hsq₃ : 0 ≤ (p₂-p₃)^2 := sq_nonneg _
  have ht2 : 0 ≤ t^2 := sq_nonneg _
  nlinarith

#print axioms private_deficit_algebra
#print axioms stationary_field_inequality
#print axioms approximate_private_error_bounds
#print axioms approximate_private_degree_bound
#print axioms approximate_stationary_field_inequality
#print axioms q_negative
#print axioms H_positive
#print axioms B_positive
#print axioms lower_endpoint_negative
#print axioms upper_endpoint_negative
#print axioms no_large_cell
#print axioms aggregate_contradiction

end NonuniformSharpNumerics
