import Submission.Partial.FivePointCluster

/-! A nonconstant linear denominator whose resultant vanishes. -/

namespace Independent208DegenerateLinear

/-- Away from the zero of the linear denominator, the curve is a linear graph. -/
theorem linear_graph_of_resultant_zero
    (a₀ a₁ a₂ b₀ b₁ x y : ℝ)
    (hb₁ : b₁ ≠ 0) (hden : b₀+b₁*x ≠ 0)
    (hres : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 = 0)
    (hcurve : a₀+a₁*x+a₂*x^2+(b₀+b₁*x)*y = 0) :
    y = -(a₁*b₁-a₂*b₀)/b₁^2-(a₂/b₁)*x := by
  have hfactor : (b₀+b₁*x)*(b₁^2*y+(a₁*b₁-a₂*b₀)+a₂*b₁*x) = 0 := by
    calc
      _ = b₁^2*(a₀+a₁*x+a₂*x^2+(b₀+b₁*x)*y) -
          (a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2) := by ring
      _ = 0 := by rw [hcurve, hres]; ring
  have hlinear : b₁^2*y+(a₁*b₁-a₂*b₀)+a₂*b₁*x = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hden
  field_simp
  nlinarith [hlinear]

/-- Removing at most one zero of the denominator reduces the curve to a
linear graph, so the clustered quadratic-graph bound applies. -/
theorem zero_resultant_count (S : Finset ℕ) (r D X H T : ℕ)
    (a₀ a₁ a₂ b₀ b₁ : ℝ) (k : ℕ → ℕ)
    (hb₁ : b₁ ≠ 0)
    (hres : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 = 0)
    (hr : 0 < r) (hD : 0 < D) (hX : 0 < X) (hT : 0 < T)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*r^3 + 4096*H*r*D^2 < D^4)
    (hlarge : 32*H*D^3 < X*r^3)
    (hroot : ∀ d ∈ S, D ≤ d ∧ d ≤ 2*D)
    (hband : ∀ d ∈ S, X ≤ d^2*k d ∧ d^2*k d ≤ X+H)
    (hcurve : ∀ d ∈ S, a₀+a₁*(d : ℝ)+a₂*(d : ℝ)^2+
      (b₀+b₁*(d : ℝ))*(k d : ℝ)=0) :
    S.card ≤ 768*T+1 := by
  classical
  let U : Finset ℕ := S.filter (fun (d : ℕ) => b₀+b₁*(d : ℝ) ≠ 0)
  let E : Finset ℕ := S.filter (fun (d : ℕ) => b₀+b₁*(d : ℝ) = 0)
  have he : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' : b₀+b₁*(a : ℝ) = 0 := (Finset.mem_filter.mp ha).2
    have hb' : b₀+b₁*(b : ℝ) = 0 := (Finset.mem_filter.mp hb).2
    have hmul : b₁*(a : ℝ) = b₁*(b : ℝ) := by linarith
    have heq : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ hb₁ hmul
    exact_mod_cast heq
  have hu : U.card ≤ 768*T := by
    apply Independent208FivePointCluster.quadratic_graph_witness_count U r D X H T
      (-(a₁*b₁-a₂*b₀)/b₁^2) (-(a₂/b₁)) 0 k
      hr hD hX hT hscale hsmall hlarge
    · intro d hd
      exact hroot d (Finset.mem_filter.mp hd).1
    · intro d hd
      exact hband d (Finset.mem_filter.mp hd).1
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hg := linear_graph_of_resultant_zero a₀ a₁ a₂ b₀ b₁ (d : ℝ) (k d : ℝ)
        hb₁ hd'.2 hres (hcurve d hd'.1)
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using hg
  have hcard : U.card+E.card = S.card := by
    simpa only [U, E, not_not] using
      (Finset.card_filter_add_card_filter_not (s := S) (fun d => b₀+b₁*(d : ℝ) ≠ 0))
  omega

/-- Integer-coefficient version of the zero-resultant curve count. -/
theorem zero_resultant_count_int (S : Finset ℕ) (r D X H T : ℕ)
    (a₀ a₁ a₂ b₀ b₁ : ℤ) (k : ℕ → ℕ)
    (hb₁ : b₁ ≠ 0)
    (hres : a₂*b₀^2-a₁*b₀*b₁+a₀*b₁^2 = 0)
    (hr : 0 < r) (hD : 0 < D) (hX : 0 < X) (hT : 0 < T)
    (hscale : H*D^2 ≤ T^2*X)
    (hsmall : 192*X*r^3 + 4096*H*r*D^2 < D^4)
    (hlarge : 32*H*D^3 < X*r^3)
    (hroot : ∀ d ∈ S, D ≤ d ∧ d ≤ 2*D)
    (hband : ∀ d ∈ S, X ≤ d^2*k d ∧ d^2*k d ≤ X+H)
    (hcurve : ∀ d ∈ S, a₀+a₁*(d : ℤ)+a₂*(d : ℤ)^2+
      (b₀+b₁*(d : ℤ))*(k d : ℤ)=0) :
    S.card ≤ 768*T+1 := by
  apply zero_resultant_count S r D X H T (a₀ : ℝ) (a₁ : ℝ) (a₂ : ℝ)
    (b₀ : ℝ) (b₁ : ℝ) k
  · exact_mod_cast hb₁
  · exact_mod_cast hres
  · exact hr
  · exact hD
  · exact hX
  · exact hT
  · exact hscale
  · exact hsmall
  · exact hlarge
  · exact hroot
  · exact hband
  · intro d hd
    exact_mod_cast hcurve d hd

end Independent208DegenerateLinear
