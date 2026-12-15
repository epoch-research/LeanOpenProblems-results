import Submission.Partial.FivePointCluster

/-! The constant-denominator auxiliary-curve case. -/

namespace Independent208FivePointDegenerate

/-- If the coefficient of `d*k` is zero and the coefficient of `k` is
nonzero, the auxiliary curve is a quadratic graph and obeys the clustered
square-root-scale witness bound. -/
theorem constant_denominator_count (S : Finset ℕ) (r D X H T : ℕ)
    (a₀ a₁ a₂ b₀ : ℤ) (k : ℕ → ℕ)
    (hb₀ : b₀ ≠ 0)
    (hr : 0 < r) (hD : 0 < D) (hX : 0 < X) (hT : 0 < T)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*r^3 + 4096*H*r*D^2 < D^4)
    (hlarge : 32*H*D^3 < X*r^3)
    (hroot : ∀ d ∈ S, D ≤ d ∧ d ≤ 2*D)
    (hband : ∀ d ∈ S, X ≤ d^2*k d ∧ d^2*k d ≤ X+H)
    (hcurve : ∀ d ∈ S, a₀+a₁*(d : ℤ)+a₂*(d : ℤ)^2+b₀*(k d : ℤ)=0) :
    S.card ≤ 768*T := by
  apply Independent208FivePointCluster.quadratic_graph_witness_count S r D X H T
    (-(a₀ : ℝ)/(b₀ : ℝ)) (-(a₁ : ℝ)/(b₀ : ℝ)) (-(a₂ : ℝ)/(b₀ : ℝ)) k
    hr hD hX hT hscale hsmall hlarge hroot hband
  intro d hd
  have hb : (b₀ : ℝ) ≠ 0 := by exact_mod_cast hb₀
  have hc : (a₀ : ℝ)+(a₁ : ℝ)*(d : ℝ)+(a₂ : ℝ)*(d : ℝ)^2+
      (b₀ : ℝ)*(k d : ℝ)=0 := by exact_mod_cast hcurve d hd
  have heq : (b₀ : ℝ)*(k d : ℝ)=-(a₀ : ℝ)-(a₁ : ℝ)*(d : ℝ)-(a₂ : ℝ)*(d : ℝ)^2 := by
    linarith
  calc
    (k d : ℝ) = ((b₀ : ℝ)*(k d : ℝ))/(b₀ : ℝ) := by field_simp
    _ = (-(a₀ : ℝ)/(b₀ : ℝ)) + (-(a₁ : ℝ)/(b₀ : ℝ))*(d : ℝ) +
        (-(a₂ : ℝ)/(b₀ : ℝ))*(d : ℝ)^2 := by rw [heq]; ring

/-- A nonzero integer polynomial of degree at most two has at most two
natural-number roots. -/
theorem quadratic_root_card_le_two (S : Finset ℕ) (a₀ a₁ a₂ : ℤ)
    (hnonzero : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0)
    (hroot : ∀ d ∈ S, a₀ + a₁*(d : ℤ) + a₂*(d : ℤ)^2 = 0) :
    S.card ≤ 2 := by
  by_contra hcard
  have hcard' : 2*1+1 ≤ S.card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz⟩ :=
    Independent208Determinant.three_separated S 1 hcard'
  have hxy' : (x : ℤ) ≠ (y : ℤ) := by
    exact_mod_cast (show x ≠ y by omega)
  have hyz' : (y : ℤ) ≠ (z : ℤ) := by
    exact_mod_cast (show y ≠ z by omega)
  have hxz' : (x : ℤ) ≠ (z : ℤ) := by
    exact_mod_cast (show x ≠ z by omega)
  have hx0 := hroot x hx
  have hy0 := hroot y hy
  have hz0 := hroot z hz
  have hprod : a₂*((x : ℤ)-(y : ℤ))*((y : ℤ)-(z : ℤ))*((x : ℤ)-(z : ℤ)) = 0 := by
    calc
      _ = (a₀+a₁*(x : ℤ)+a₂*(x : ℤ)^2)*((y : ℤ)-(z : ℤ)) +
          (a₀+a₁*(y : ℤ)+a₂*(y : ℤ)^2)*((z : ℤ)-(x : ℤ)) +
          (a₀+a₁*(z : ℤ)+a₂*(z : ℤ)^2)*((x : ℤ)-(y : ℤ)) := by ring
      _ = 0 := by rw [hx0, hy0, hz0]; ring
  have ha₂ : a₂ = 0 := by
    have h1 : a₂*((x : ℤ)-(y : ℤ))*((y : ℤ)-(z : ℤ)) = 0 :=
      (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxz')
    have h2 : a₂*((x : ℤ)-(y : ℤ)) = 0 :=
      (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hyz')
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hxy')
  have hlinear : a₁*((x : ℤ)-(y : ℤ)) = 0 := by
    rw [ha₂] at hx0 hy0
    nlinarith only [hx0, hy0]
  have ha₁ : a₁ = 0 :=
    (mul_eq_zero.mp hlinear).resolve_right (sub_ne_zero.mpr hxy')
  have ha₀ : a₀ = 0 := by
    rw [ha₁, ha₂] at hx0
    simpa using hx0
  exact hnonzero.elim (fun h => h ha₀) (fun h => h.elim (fun h => h ha₁) (fun h => h ha₂))

end Independent208FivePointDegenerate
