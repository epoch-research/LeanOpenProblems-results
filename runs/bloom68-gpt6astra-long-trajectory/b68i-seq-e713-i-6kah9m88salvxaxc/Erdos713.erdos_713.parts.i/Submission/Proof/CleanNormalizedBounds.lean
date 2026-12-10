import Submission.Proof.ModelFiniteEndpoint

/-! Graph-level normalized joins for the actual R139 X-score and R126 repair
energy. P3 smallness and nearregularity are conclusions, not hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext TripleCore TripleCore.Actual
open scoped BigOperators Classical
namespace F160Bridge
noncomputable section
variable {V : Type*} [Fintype V]

theorem sqrt_three_bounds : 1 ≤ Real.sqrt (3 : ℝ) ∧ Real.sqrt (3 : ℝ) ≤ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h0 := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

/-- Degree cap measured against the original physical order. -/
theorem twice_edges_le_degree_cap (J : SimpleGraph V) {D : ℝ}
    (hd : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V : ℝ)) :
    2 * (J.edgeFinset.card : ℝ) ≤ D * densityScale (Fintype.card V) := by
  have he : (∑ x : V, (J.degree x : ℝ)) = 2 * (J.edgeFinset.card : ℝ) := by
    exact_mod_cast J.sum_degrees_eq_twice_card_edges
  have h := sum_le_sum (s := (univ : Finset V)) (fun x _ => hd x)
  rw [he] at h
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [densityScale_eq]
  nlinarith only [h]

/-- The true positive context moment and true degree-variance repair energy.
Only clean rank-ten clustering, density, degree cap, and X are supplied. -/
theorem clean_normalized_bounds (J B : SimpleGraph V)
    (hcl : LocallyClustered J B) (hr : RankBound J B 10)
    (hc : Density160.Clean J B) (hn : 0 < Fintype.card V)
    {t D : ℝ} (ht : 0 < t)
    (hd : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V : ℝ))
    (hDs : D / Real.sqrt (Fintype.card V : ℝ) ≤ t)
    (hdens : (Real.sqrt 3 / 2 - 2*t) * densityScale (Fintype.card V) ≤
      (J.edgeFinset.card : ℝ))
    (hX : (ModelAudit.X J B : ℝ) ≤ t * (Fintype.card V : ℝ)^2) :
    (P3 J B : ℝ) / (Fintype.card V : ℝ)^2 ≤ 100000*t ∧
      (degreeVariance J (criticalMu (Fintype.card V)) + (N3 J B : ℝ) + (P3 J B : ℝ)) /
        (Fintype.card V : ℝ)^2 ≤ 200022*t := by
  let n : ℕ := Fintype.card V
  let s : ℝ := Real.sqrt (n : ℝ)
  let S : ℝ := densityScale n
  let c : ℝ := Real.sqrt 3
  let e : ℝ := J.edgeFinset.card
  let X : ℝ := ModelAudit.X J B
  let P : ℝ := P3 J B
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hn0
  have hS : 0 < S := by dsimp [S]; rw [densityScale_eq]; positivity
  have hq : (0 : ℝ) < (n : ℝ)^2 := sq_pos_of_pos hn0
  have hc1 : 1 ≤ c := sqrt_three_bounds.1
  have hc2 : c ≤ 2 := sqrt_three_bounds.2
  have hc0 : 0 < c := by linarith
  have hscale : s*S = (n : ℝ)^2 := sqrt_scale n
  have hmu : criticalMu n = c*s := criticalMu_eq n
  have hcap : 2*e ≤ D*S := twice_edges_le_degree_cap J hd
  have hdef : c/2*S-e ≤ 2*t*S := by
    change (c/2-2*t)*S ≤ e at hdens
    nlinarith only [hdens]
  have htangent : e + (Density160.Voff J B : ℝ)/40 + c*P/(40000*s) ≤
      c/2*S + c*(X+2*e-(n : ℝ))/(4*s) := by
    simpa only [e, c, P, X, n, S, s, densityScale_eq, mul_assoc] using
      ModelAudit.density_tangent_X J B hcl hr hc hn
  have htangent' : e + c*P/(40000*s) ≤ c/2*S + c*(X+2*e)/(4*s) := by
    have hv : (0 : ℝ) ≤ Density160.Voff J B := Nat.cast_nonneg _
    have htail : c*(X+2*e-(n : ℝ))/(4*s) ≤ c*(X+2*e)/(4*s) := by
      gcongr
      linarith only [hn0.le]
    linarith
  have hraw : c*P/(40000*s) ≤ 2*t*S + c*(t*(n : ℝ)^2 + D*S)/(4*s) := by
    have htail : c*(X+2*e)/(4*s) ≤ c*(t*(n : ℝ)^2+D*S)/(4*s) := by
      gcongr
    linarith
  have hraw' : c*P/(40000*s) ≤ (2*t+c*t/4+c*D/(4*s))*S := by
    have heq : 2*t*S + c*(t*(n : ℝ)^2+D*S)/(4*s) =
        (2*t+c*t/4+c*D/(4*s))*S := by
      rw [← hscale]
      field_simp
      ring
    rwa [heq] at hraw
  have hPscale : c*P/(40000*s) = (c/40000 * (P/(n : ℝ)^2))*S := by
    rw [← hscale]
    field_simp
  rw [hPscale] at hraw'
  have hcoeff := (mul_le_mul_iff_left₀ hS).mp hraw'
  have hpwindow : P/(n : ℝ)^2 ≤
      (40000/c)*(2*t+c*t/4+c*D/(4*s)) := by
    calc
      _ ≤ (2*t+c*t/4+c*D/(4*s))/(c/40000) := by
        apply (le_div_iff₀ (by positivity : 0 < c/40000)).mpr
        nlinarith only [hcoeff]
      _ = _ := by field_simp
  have hP : P/(n : ℝ)^2 ≤ 100000*t := hpwindow.trans
    (ModelAudit.numeric_P_window hc1 ht.le hs hDs)
  refine ⟨hP, ?_⟩
  have henergy := ModelAudit.critical_energy_X J B hcl
  have hdef' : 4*criticalMu n*(c/2*S-e) ≤ 4*criticalMu n*(2*t*S) :=
    mul_le_mul_of_nonneg_left hdef (mul_nonneg (by norm_num) (criticalMu_pos hn).le)
  have henergy' : degreeVariance J (criticalMu n) + (N3 J B : ℝ) + P ≤
      4*criticalMu n*(2*t*S) + 3*t*(n : ℝ)^2 + 2*P + 3*D*S := by
    change degreeVariance J (criticalMu n)+(N3 J B : ℝ)+P ≤
      4*criticalMu n*(c/2*S-e)+3*X+2*P+6*e-3*(n : ℝ) at henergy
    change X ≤ t*(n : ℝ)^2 at hX
    nlinarith only [henergy, hdef', hX, hcap, hn0.le]
  have henergy'' : degreeVariance J (criticalMu n) + (N3 J B : ℝ) + P ≤
      (8*c*t+3*t+2*(P/(n : ℝ)^2)+3*D/s)*(n : ℝ)^2 := by
    have heq : 4*criticalMu n*(2*t*S)+3*t*(n : ℝ)^2+2*P+3*D*S =
        (8*c*t+3*t+2*(P/(n : ℝ)^2)+3*D/s)*(n : ℝ)^2 := by
      rw [hmu, ← hscale]
      field_simp
      ring
    rwa [heq] at henergy'
  have hnorm : (degreeVariance J (criticalMu n)+(N3 J B : ℝ)+P)/(n : ℝ)^2 ≤
      8*c*t+3*t+2*(P/(n : ℝ)^2)+3*D/s := (div_le_iff₀ hq).mpr henergy''
  exact hnorm.trans (ModelAudit.numeric_energy_window hc2 ht.le hDs hP)

/-- Multiplication back by the positive ORIGINAL order square, for direct use
in the finite repair theorem and its actual packet-Xi inequality. -/
theorem clean_quadratic_bounds (J B : SimpleGraph V)
    (hcl : LocallyClustered J B) (hr : RankBound J B 10)
    (hc : Density160.Clean J B) (hn : 0 < Fintype.card V)
    {t D : ℝ} (ht : 0 < t)
    (hd : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V : ℝ))
    (hDs : D / Real.sqrt (Fintype.card V : ℝ) ≤ t)
    (hdens : (Real.sqrt 3 / 2 - 2*t) * densityScale (Fintype.card V) ≤
      (J.edgeFinset.card : ℝ))
    (hX : (ModelAudit.X J B : ℝ) ≤ t * (Fintype.card V : ℝ)^2) :
    (P3 J B : ℝ) ≤ (100000*t) * (Fintype.card V : ℝ)^2 ∧
      degreeVariance J (criticalMu (Fintype.card V)) + (N3 J B : ℝ) + (P3 J B : ℝ) ≤
        (200022*t) * (Fintype.card V : ℝ)^2 := by
  obtain ⟨hp, hE⟩ := clean_normalized_bounds J B hcl hr hc hn ht hd hDs hdens hX
  have hn0 : (0 : ℝ) < (Fintype.card V : ℝ)^2 := by positivity
  exact ⟨(div_le_iff₀ hn0).mp hp, (div_le_iff₀ hn0).mp hE⟩

end
end F160Bridge
