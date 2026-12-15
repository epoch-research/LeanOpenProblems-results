import Submission.Partial.FivePointHeightAuto
import Submission.Partial.ResultantCount

/-! Quantitative nondegenerate-curve count at the five-point scale. -/

namespace Independent208FivePointCurveBound

/-- At fifth-root scale, a finite set of square-divisor witnesses lies on a
common bounded-height integer curve. If that curve is nondegenerate, its
cardinality has a uniform bound of every fixed power in terms of the height. -/
theorem cell_curve_with_nondegenerate_count (S : Finset ℤ) (k : ℤ → ℤ) (q : ℕ)
    (D L X H T : ℝ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hT : 0 < T)
    (hXT : X ≤ T^5) (hXHT : X*H ≤ T^6) (hHT : H ≤ T^2)
    (hcell : 10*T*L ≤ D)
    (hroot : ∀ d ∈ S, D ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2*D)
    (hspan : ∀ d ∈ S, ∀ e ∈ S, |(d : ℝ)-(e : ℝ)| ≤ L)
    (herr : ∀ d ∈ S, |(d : ℝ)^2*(k d : ℝ)-X| ≤ H) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      (∀ d ∈ S, A₀+A₁*d+A₂*d^2+(B₀+B₁*d)*k d = 0) ∧
      (B₁ ≠ 0 → A₂*B₀^2-A₁*B₀*B₁+A₀*B₁^2 ≠ 0 →
        (S.card : ℝ)^q ≤ ((2^q * ((q.factorial * 2^q)^(2^q)) : ℕ) : ℝ) *
          (3*((5*(1+2*D+(X+H))^2)^4)^3)) := by
  let d : {x : ℤ // x ∈ S} → ℤ := fun x => x.val
  let f : {x : ℤ // x ∈ S} → ℤ := fun x => k x.val
  obtain ⟨a₀,a₁,a₂,b₀,b₁,hnon,hcoef,hcurve⟩ :=
    Independent208FivePointHeight.bounded_curve_at_fifth_root_scales D L X H T d f
      hD hL hX hH hT hXT hXHT hHT hcell
      (fun x => hroot x.val x.property)
      (fun x y => hspan x.val x.property y.val y.property)
      (fun x => herr x.val x.property)
  refine ⟨a₀,a₁,a₂,b₀,b₁,hnon,?_,?_⟩
  · intro x hx
    exact hcurve ⟨x,hx⟩
  · intro hb hR
    have hM : 0 ≤ (5*(1+2*D+(X+H))^2)^4 := by positivity
    apply Independent208ResultantCount.roots_pow_le_of_coefficient_bound
      q S k a₀ a₁ a₂ b₀ b₁ _ hb hR
    · intro x hx
      exact hcurve ⟨x,hx⟩
    · exact hM
    · exact hcoef.1
    · exact hcoef.2.1
    · exact hcoef.2.2.1
    · exact hcoef.2.2.2.1
    · exact hcoef.2.2.2.2

end Independent208FivePointCurveBound
