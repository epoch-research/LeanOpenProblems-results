import Submission.Proof.ComponentExcess
import Submission.Proof.R10Density
import Submission.Proof.ModelBudget

/-! New finite X-budget consequences of the ACTUAL R131 score and R126
variance identity. No light-count premise is removed from an old theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open Finset ActualContext TripleCore TripleCore.Actual
open scoped BigOperators Classical
namespace ModelAudit
noncomputable section
variable {V : Type*} [Fintype V]

theorem density_square_X (J B : SimpleGraph V) (hcl : LocallyClustered J B)
    (hr : RankBound J B 10) (hc : Density160.Clean J B) :
    (2*(J.edgeFinset.card : ℝ)+(Density160.Voff J B : ℝ)/20)^2 ≤
      3*(Fintype.card V : ℝ)*((Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)+
        (X J B : ℝ)+2*(J.edgeFinset.card : ℝ)-(P3 J B : ℝ)/10000) := by
  have hs := Density160.sharp_score J B hcl hr hc
  have h0 : 0 ≤ 2*(J.edgeFinset.card : ℝ)+(Density160.Voff J B : ℝ)/20 := by positivity
  have hh := (sq_le_sq₀ h0 (h0.trans hs)).mpr hs
  have hQ := Q_budget_X_real J B hcl
  have hb : (Q J B : ℝ)-(P3 J B : ℝ)/10000 ≤
      (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)+(X J B : ℝ)+
        2*(J.edgeFinset.card : ℝ)-(P3 J B : ℝ)/10000 := by linarith
  exact (hh.trans (Density160.score_cauchy J B hcl hr)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem density_tangent_X (J B : SimpleGraph V) (hcl : LocallyClustered J B)
    (hr : RankBound J B 10) (hc : Density160.Clean J B) (hn : 0 < Fintype.card V) :
    (J.edgeFinset.card : ℝ)+(Density160.Voff J B : ℝ)/40+
      Real.sqrt 3*(P3 J B : ℝ)/(40000*Real.sqrt (Fintype.card V)) ≤
      Real.sqrt 3/2*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V)+
        Real.sqrt 3*((X J B : ℝ)+2*(J.edgeFinset.card : ℝ)-(Fintype.card V : ℝ))/
          (4*Real.sqrt (Fintype.card V)) := by
  have hs := density_square_X J B hcl hr hc
  have h := Density160.density_tangent (n := (Fintype.card V : ℝ))
    (T := 2*(J.edgeFinset.card : ℝ)+(Density160.Voff J B : ℝ)/20)
    (B := (X J B : ℝ)+2*(J.edgeFinset.card : ℝ)-(Fintype.card V : ℝ))
    (P := (P3 J B : ℝ)) (by exact_mod_cast hn) (by convert hs using 1 <;> ring)
  ring_nf at h ⊢
  linarith

/-- Exact finite variance reserve before normalized parameter estimates. -/
theorem critical_energy_X (J B : SimpleGraph V) (hcl : LocallyClustered J B) :
    degreeVariance J (criticalMu (Fintype.card V)) + (N3 J B : ℝ)+(P3 J B : ℝ) ≤
      4*criticalMu (Fintype.card V)*
        (Real.sqrt 3/2*densityScale (Fintype.card V)-(J.edgeFinset.card : ℝ))+
      3*(X J B : ℝ)+2*(P3 J B : ℝ)+6*(J.edgeFinset.card : ℝ)-3*(Fintype.card V : ℝ) := by
  rw [variance_moment_identity J B hcl,criticalMu_sq,mul_sub,critical_peak_identity]
  nlinarith only [Q_budget_X_real J B hcl]

theorem actual_repair_constant_ten : repairModulus 10 = 447912000 := by
  norm_num [TripleCore.repairModulus,TripleCore.incidenceB,TripleCore.multiplicity,Nat.choose]

/-- The claimed very coarse uniform positive-moment numeric allowance. -/
theorem numeric_P_window {c t s D : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t)
    (hs : 0 < s) (hDs : D/s ≤ t) :
    (40000/c)*(2*t+c*t/4+c*D/(4*s)) ≤ 100000*t := by
  have hc0 : 0 < c := by linarith
  have hdiv : t/c ≤ t := (div_le_iff₀ hc0).mpr (by nlinarith)
  have he : (40000/c)*(2*t+c*t/4+c*D/(4*s)) =
      80000*(t/c)+10000*t+10000*(D/s) := by field_simp; ring
  rw [he]
  linarith

theorem numeric_energy_window {c t s D p : ℝ} (hc : c ≤ 2) (ht : 0 ≤ t)
    (hDs : D/s ≤ t) (hp : p ≤ 100000*t) :
    8*c*t+3*t+2*p+3*D/s ≤ 200022*t := by
  have hh := mul_le_mul_of_nonneg_right hc ht
  simp only [mul_div_assoc]
  nlinarith

theorem numeric_model_window {c t E : ℝ} (hc : 1 ≤ c) (ht : 0 < t)
    (hE : E ≤ 200022*t) :
    t+(447912000/c)*E < (1000000*(447912000+1):ℝ)*t := by
  have hc0 : 0 < c := by linarith
  have hcoeff : 0 ≤ 447912000/c := by positivity
  have hcoeff' : 447912000/c ≤ (447912000:ℝ) :=
    (div_le_iff₀ hc0).mpr (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_left hE hcoeff
  have h2 := mul_le_mul_of_nonneg_right hcoeff' (show 0 ≤ 200022*t by positivity)
  nlinarith

theorem numeric_Xi_window {t : ℝ} (ht : 0 < t) :
    (1+100000/3:ℝ)*t < (1000000*(447912000+1):ℝ)*t := by nlinarith

/-- The explicitly paid high-degree isolation bill; D is chosen AFTER t. -/
theorem degree_cut_window {t D : ℝ} (ht : 0 < t) (hD : 32*116^2/t ≤ D) :
    8*116^2/D ≤ t/4 := by
  have hp : (0:ℝ) < 32*116^2/t := by positivity
  have hD0 := hp.trans_le hD
  apply (div_le_iff₀ hD0).mpr
  have hb := (div_le_iff₀ ht).mp hD
  nlinarith

end
end ModelAudit
