import Submission.Proof.R10Mixture
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext
namespace Density160
noncomputable section
open scoped Classical

/-- Tangency from a square inequality; no logarithmic or differentiability
claim is used. The original positive carrier order fixes the denominator. -/
theorem density_tangent {n T B P : ℝ} (hn : 0 < n)
    (h : T^2 ≤ 3*n*(n^2+B-P/10000)) :
    T + Real.sqrt 3*P/(20000*Real.sqrt n) ≤
      Real.sqrt 3*n*Real.sqrt n + Real.sqrt 3*B/(2*Real.sqrt n) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have h3 : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt n)^2 = n := Real.sq_sqrt hn.le
  have h32 : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  let A : ℝ := Real.sqrt 3*n*Real.sqrt n
  have hA : 0 < A := by dsimp [A]; positivity
  have hA2 : A^2 = 3*n^3 := by dsimp [A]; rw [mul_pow,mul_pow,h32,hs2]; ring
  have htan : T ≤ (T^2+A^2)/(2*A) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*A)).mpr
    nlinarith [sq_nonneg (T-A)]
  have hbound := div_le_div_of_nonneg_right (add_le_add_right h (A^2)) (by positivity : 0 ≤ 2*A)
  have hformula : (3*n*(n^2+B-P/10000)+A^2)/(2*A) =
      Real.sqrt 3*n*Real.sqrt n + Real.sqrt 3*B/(2*Real.sqrt n) -
        Real.sqrt 3*P/(20000*Real.sqrt n) := by
    rw [hA2]
    dsimp [A]
    field_simp
    ring_nf
    simp only [h32,hs2]
    ring
  rw [add_comm (A^2) (T^2),add_comm (A^2) (3*n*(n^2+B-P/10000)),hformula] at hbound
  linarith

variable {V : Type*} [Fintype V]

theorem score_cauchy (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) :
    (score J H)^2 ≤ 3*(Fintype.card V : ℝ)*((Q J H : ℝ)-(P3 J H : ℝ)/10000) := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ))
    (fun x => Real.sqrt (3*q J H x))
  have hq (x : V) : 0 ≤ 3*q J H x := mul_nonneg (by norm_num) (q_nonneg J H hr x)
  simp only [one_mul,one_pow,Real.sq_sqrt (hq _),sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  rw [← mul_sum,sum_q J H hcl] at hh
  simpa only [score,mul_left_comm,mul_assoc] using hh

/-- Exact finite one-Q law, including n(n-1), all context diagonals and the
positive triple moment. There is no supplied small-P assumption. -/
theorem finite_density_square (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) (hc : Clean J H) :
    (2*(J.edgeFinset.card : ℝ)+(Voff J H : ℝ)/20)^2 ≤
      3*(Fintype.card V : ℝ)*((Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) +
        4*(lightCount J H : ℝ)+20*(J.edgeFinset.card : ℝ)-(P3 J H : ℝ)/10000) := by
  have hs := sharp_score J H hcl hr hc
  have h0 : 0 ≤ 2*(J.edgeFinset.card : ℝ)+(Voff J H : ℝ)/20 := by positivity
  have hh := (sq_le_sq₀ h0 (h0.trans hs)).mpr hs
  have hQ := Q_budget_real J H hcl hr
  have hb : (Q J H : ℝ)-(P3 J H : ℝ)/10000 ≤
      (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)+4*(lightCount J H : ℝ)+
        20*(J.edgeFinset.card : ℝ)-(P3 J H : ℝ)/10000 := by norm_num at hQ; linarith
  exact (hh.trans (score_cauchy J H hcl hr)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

/-- Final actual rank-ten law. All quantities are computed from these very J,H
on V; n includes every isolate. n*sqrt(n) is n^(3/2). -/
theorem finite_density (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) (hc : Clean J H) (hn : 0 < Fintype.card V) :
    2*(J.edgeFinset.card : ℝ)+(Voff J H : ℝ)/20 +
      Real.sqrt 3*(P3 J H : ℝ)/(20000*Real.sqrt (Fintype.card V)) ≤
        Real.sqrt 3*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) +
          Real.sqrt 3*(4*(lightCount J H : ℝ)+20*(J.edgeFinset.card : ℝ)-(Fintype.card V : ℝ)) /
            (2*Real.sqrt (Fintype.card V)) := by
  apply density_tangent (by exact_mod_cast hn)
  have hh := finite_density_square J H hcl hr hc
  convert hh using 1 <;> first | rfl | ring

/-- Positive-P is a conclusion with the same actual statistics and denominator. -/
theorem finite_positive_moment (J H : SimpleGraph V) (hcl : LocallyClustered J H)
    (hr : RankBound J H 10) (hc : Clean J H) (hn : 0 < Fintype.card V) :
    Real.sqrt 3*(P3 J H : ℝ)/(20000*Real.sqrt (Fintype.card V)) ≤
      Real.sqrt 3*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) - 2*(J.edgeFinset.card : ℝ) -
        (Voff J H : ℝ)/20 + Real.sqrt 3*
          (4*(lightCount J H : ℝ)+20*(J.edgeFinset.card : ℝ)-(Fintype.card V : ℝ)) /
            (2*Real.sqrt (Fintype.card V)) := by
  linarith [finite_density J H hcl hr hc hn]

end
end Density160
