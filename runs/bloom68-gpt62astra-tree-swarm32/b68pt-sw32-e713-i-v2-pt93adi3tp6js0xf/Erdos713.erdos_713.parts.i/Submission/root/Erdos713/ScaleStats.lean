import Submission.Erdos713.TrimProfile
import Submission.Erdos713.WalkFail

/-! Convenient power hierarchy for applying the book estimates to finite partitions. -/
open Finset SimpleGraph
open scoped BigOperators
namespace Lac713.Stability
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}

lemma pow_scale {e : ℝ} (he : 0 ≤ e) (hle : e ≤ 1/100) {i j : ℕ} (hij : i<j) :
    100*e^j ≤ e^i := by
  have hp := pow_le_pow_of_le_one he (by linarith : e≤1) (show i+1≤j by omega)
  rw [pow_succ] at hp
  have h := mul_le_mul_of_nonneg_left (show 100*e≤1 by linarith) (show 0 ≤ e^i by positivity)
  linarith only [hp,h]

private lemma stats_from_residual (P : Profile G L) {t s : ℕ} (D e : ℝ) (he : 0<e)
    (he' : e≤1/100) (ht : 0<(t:ℝ)) (hs : (s:ℝ)=e^8*t)
    (hscale : D^2 = Fintype.card V*(t:ℝ))
    (hr : cleanVar P t + tubeGap P ≤ 13*e^40*(Fintype.card V:ℝ)^2*t^2)
    (hbad : badMass G P.clean ≤ e^40*Fintype.card V*D^2) :
    failMass P t s ≤ e^12*Fintype.card V*D^2 ∧
    pairDev G t ≤ e*(Fintype.card V:ℝ)^2*t := by
  let n : ℝ := Fintype.card V
  have hn : 0≤n := by dsimp [n]; positivity
  change D^2=n*t at hscale
  change cleanVar P t+tubeGap P ≤ 13*e^40*n^2*(t:ℝ)^2 at hr
  have hbad' : badMass G P.clean ≤ e^40*n^2*t := by
    change badMass G P.clean ≤ e^40*n*D^2 at hbad
    rw [hscale] at hbad; linarith only [hbad]
  have hel : e≤1 := by linarith
  have hs' : (s:ℝ) ≤ t := by
    rw [hs]; exact mul_le_of_le_one_left ht.le (pow_le_one₀ he.le hel)
  have hv := cleanVar_nonneg P (t:ℝ)
  have hg := tubeGap_nonneg P
  have h40 := pow_scale he.le he' (show 28<40 by decide)
  constructor
  · have hF := failMass_bound P t s
    have hC := mul_le_mul_of_nonneg_right (show 4*(t:ℝ)+2*s≤6*t by linarith only [hs']) hv
    have hT := mul_le_mul_of_nonneg_right (show 2*(s:ℝ)≤6*t by linarith only [hs', ht]) hg
    have hR := mul_le_mul_of_nonneg_left hr (show 0 ≤ 6*(t:ℝ) by positivity)
    have hb := mul_le_mul_of_nonneg_left hbad' (sq_nonneg (s:ℝ))
    have h : (s:ℝ)^2*failMass P t s ≤ 78*e^40*n^2*t^3 + (s:ℝ)^2*(e^40*n^2*t) := by
      linarith only [hF, hC, hT, hR, hb]
    have h56 := pow_le_pow_of_le_one he.le hel (show 40≤56 by decide)
    have hsmall := mul_le_mul_of_nonneg_right (show 78*e^40+e^56 ≤ e^28 by
      linarith only [h40,h56,pow_nonneg he.le 40]) (show 0≤n^2*(t:ℝ)^3 by positivity)
    change failMass P t s ≤ e^12*n*D^2
    rw [hscale]
    apply le_of_mul_le_mul_left (a := (s:ℝ)^2) _ (by rw [hs]; positivity)
    rw [hs] at h ⊢
    linarith only [h,hsmall]
  · have h := pairDev_bound P (t:ℝ) (e^12*t) (by positivity)
    have hb := mul_le_mul_of_nonneg_left hbad' (show 0≤2*(e^12*t) by positivity)
    change 2*(e^12*t)*pairDev G t ≤ n^2*(e^12*t)^2+cleanVar P t+2*(e^12*t)*badMass G P.clean at h
    have h24 := pow_scale he.le he' (show 13<24 by decide)
    have h40' := pow_scale he.le he' (show 13<40 by decide)
    have h52 := pow_scale he.le he' (show 13<52 by decide)
    have hsmall := mul_le_mul_of_nonneg_right
      (show e^24+13*e^40+2*e^52 ≤ 2*e^13 by linarith only [h24,h40',h52,pow_nonneg he.le 13])
      (show 0≤n^2*(t:ℝ)^2 by positivity)
    change pairDev G t ≤ e*n^2*t
    apply le_of_mul_le_mul_left (a := 2*(e^12*t)) _ (by positivity)
    linarith only [h,hb,hr,hg,hsmall]

/-- Near-optimal degree sum and a book budget produce a bounded-degree subgraph with
few local tube failures and near-constant common-neighbor counts in $L^1$. -/
lemma profile_stats (P : Profile G L) {t s : ℕ} (D e : ℝ) (hD : 1≤D) (he : 0<e)
    (he' : e≤1/100) (ht : 0<(t:ℝ)) (hs : (s:ℝ)=e^8*t)
    (hscale : D^2 = Fintype.card V*(t:ℝ))
    (hbook : ∀y x, G.Adj y x → (P.tube y x).card + ((P.tube x y).card:ℝ) ≤ 2*((1+e^200)*t))
    (hbad : badMass G P.clean ≤ (e^200/2)*Real.sqrt D*degSum G)
    (hden : (1-e^200)*Fintype.card V*D ≤ degSum G) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, ∃ P' : Profile H L, H≤G ∧
      (∀v, (H.degree v:ℝ) ≤ (1+e^12)*D) ∧ (1-e^12)*Fintype.card V*D ≤ degSum H ∧
      failMass P' t s ≤ e^12*Fintype.card V*D^2 ∧ pairDev H t ≤ e*(Fintype.card V:ℝ)^2*t := by
  let n : ℝ := Fintype.card V
  let a := Real.sqrt D
  have hn : 0≤n := by dsimp [n]; positivity
  have ha : 0<a := Real.sqrt_pos.mpr (by linarith)
  have ha1 : 1≤a := by simpa [a] using Real.sqrt_le_sqrt hD
  have ha2 : a^2=D := Real.sq_sqrt (by linarith)
  have ha4 : n*(t:ℝ)=a^4 := by change D^2=n*(t:ℝ) at hscale; rw [← hscale, ← ha2]; ring
  have he1 : e≤1 := by linarith
  have hs0 : 0≤degSum G := by unfold degSum; positivity
  have hs := total_tube_le P hbook
  have he200 := pow_scale he.le he' (show 0<200 by decide)
  simp only [pow_zero] at he200
  have hdouble := degSum_le_double P a (t:ℝ) (e^200) ha ht ha4 (by linarith only [he200]) hs
    (hbad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [pow_nonneg he.le 200]) ha.le) hs0))
  change degSum G ≤ 2*n*a^2 at hdouble
  have hbad2 : badMass G P.clean ≤ e^200*n*a^3 := by
    change badMass G P.clean ≤ e^200/2*a*degSum G at hbad
    linarith only [hbad, mul_le_mul_of_nonneg_left hdouble (show 0≤e^200/2*a by positivity)]
  have hden' : (1-e^200)*n*a^2 ≤ degSum G := by simpa only [ha2] using hden
  obtain ⟨H, instH, P', hHG, hmax, hvol, hbadH, hBH⟩ := regularized_profile P a (t:ℝ) (e^200) (e^50)
    ha ht ha4 (by positivity) (by linarith only [he200]) (by positivity) (pow_le_one₀ he.le he1)
    hbook hbad2 hden'
  have h40 := pow_scale he.le he' (show 40<50 by decide)
  have h50 := pow_le_one₀ he.le he1 (n := 50)
  have hmax' (v : V) : (H.degree v:ℝ) ≤ (1+e^40)*D := by
    rw [← ha2]
    apply le_trans (hmax v)
    have hkb : (1+e^50)^2 ≤ 1+e^40 := by
      nlinarith only [h40,pow_nonneg he.le 50,mul_le_mul_of_nonneg_left h50 (pow_nonneg he.le 50)]
    nlinarith only [mul_le_mul_of_nonneg_right hkb (sq_nonneg a)]
  have hq : (40*e^200)/(e^50)^2 = 40*e^100 := (div_eq_iff (by positivity : (e^50)^2≠0)).mpr (by ring)
  have h200 := pow_scale he.le he' (show 40<200 by decide)
  have h100 := pow_scale he.le he' (show 40<100 by decide)
  have hlower : 1-e^40 ≤ 1-e^200-40*e^200/(e^50)^2 := by rw [hq]; linarith only [h200,h100, pow_nonneg he.le 40]
  have hvol' : (1-e^40)*n*D ≤ degSum H := by
    rw [ha2] at hvol
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlower hn) (by linarith)).trans hvol
  have ha3 : a^3 ≤ D^2 := by rw [← ha2]; nlinarith only [mul_le_mul_of_nonneg_right ha1 (pow_nonneg ha.le 3)]
  have hbad' : badMass H P'.clean ≤ e^40*n*D^2 := hbadH.trans (by
    change e^200*n*a^3 ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.le he1 (by decide)) hn) ha3 (by positivity) (by positivity))
  have hsum' : ∑ y, ∑ z ∈ H.neighborFinset y, ((P'.tube y z).card:ℝ) ≤ (1+e^40)*t*degSum H := by
    apply le_trans (total_tube_le P' hBH)
    have hS : 0≤degSum H := by unfold degSum; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right
      (pow_le_pow_of_le_one he.le he1 (by decide : 40≤200)) 1) ht.le) hS
  have hres := combined_residual_normalized P' D (t:ℝ) (e^40) (by linarith) ht.le hscale
    (pow_nonneg he.le _) (pow_le_one₀ he.le he1) hmax' hsum' hbad' hvol'
  have hstats := stats_from_residual P' D e he he' ht ‹(s:ℝ)=e^8*t› hscale hres hbad'
  refine ⟨H,instH,P',hHG,fun v => (hmax' v).trans ?_, ?_,hstats⟩
  · exact mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_of_le_one he.le he1 (by decide : 12≤40)) 1) (by linarith)
  · apply le_trans _ hvol'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_of_le_one he.le he1 (by decide : 12≤40)) 1) hn) (by linarith)

end Lac713.Stability
