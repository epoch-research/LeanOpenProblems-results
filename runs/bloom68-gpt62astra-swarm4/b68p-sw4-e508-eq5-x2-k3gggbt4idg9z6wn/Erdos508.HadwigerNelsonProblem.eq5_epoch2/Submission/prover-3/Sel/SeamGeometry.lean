import Submission.Sel.Basic
import Submission.Sel.SharpTerminal
import Submission.Sel.PosBoundarySpindle

/-! The exact middle-seam placement of the seven-site spindle and its coarse velocities. -/
namespace HNSel.Seam
open Sharp Set Filter Metric ComplexConjugate
open scoped Topology
noncomputable section

theorem kappa_pos : 0 < sharpKappa := by
  have h : 0 ≤ sharpKappa := by
    unfold sharpKappa; apply div_nonneg _ (by norm_num)
    rw [Complex.arg_nonneg_iff]; simp [Complex.add_im,Complex.mul_im]
  apply lt_of_le_of_ne h; intro h0
  have hi := congrArg Complex.im ph_k
  rw [← h0,ph_zero,Complex.one_im] at hi
  change 0=R/6 at hi; linarith [Rpos]

/-- Directions of H,P,Q relative to the middle L. -/
def jAng (i : Fin 3) : ℝ := match i.val with | 0 => Real.pi | 1 => sixth+sixth | _ => -(sixth+sixth)
/-- Marked and residual nominal angles at D,E,T. -/
def mAng (i : Fin 3) : ℝ := match i.val with | 0 | 1 => sixth | _ => -sixth
def rAng (i : Fin 3) : ℝ := match i.val with | 0 => 2*sharpKappa - (sixth+sixth) | 1 => 2*sharpKappa-sixth | _ => sharpKappa
def base (i : Fin 3) : ℂ := phase (mAng i) - 1
def arm (i : Fin 3) : ℂ := base i + phase (rAng i)
def velocity (i : Fin 3) : ℝ := dot (Complex.I*arm i) (phase (rAng i)) / det (phase (mAng i)) (phase (rAng i))
def root33 : ℝ := R*N
lemma root33_eq : root33 = Real.sqrt 33 := by
  unfold root33 R N; rw [← Real.sqrt_mul (by norm_num)]; norm_num
lemma root33_sq : root33^2=33 := by rw [root33_eq]; norm_num
lemma root33_bounds : 5 < root33 ∧ root33 < 6 := by
  have hp : 0 ≤ root33 := root33_eq ▸ Real.sqrt_nonneg _
  constructor <;> nlinarith [root33_sq]

def speed (i : Fin 3) : ℝ := match i.val with
  | 0 => (11-5*root33)/22 | 1 => 2*root33/(15+root33) | _ => (root33-1)/(root33+1)
lemma ph_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by rw [sub_eq_add_neg,ph_add,ph_neg]

local macro "idx" : tactic => `(tactic| dsimp [mAng,rAng,jAng,speed])
local macro "phs" : tactic => `(tactic| simp only [ph_sub,ph_neg,ph_two,ph_six,ph_2k,ph_k,ph_pi])
local macro "xy" : tactic => `(tactic| norm_num [zeta,omega,eta,det,dot,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,sqrt_R])
local macro "rad" : tactic => `(tactic| (ring_nf <;> norm_num <;> try ring))

lemma transverse (i : Fin 3) : det (phase (mAng i)) (phase (rAng i)) ≠ 0 := by
  have hb := root33_bounds
  unfold root33 at hb
  fin_cases i <;> idx <;> phs <;> xy <;> ring_nf <;> norm_num <;> nlinarith [Rpos,Npos,Rbounds.1,Nbounds.2]

/-- Exact real derivatives in the order D,E,T. -/
theorem velocity_eq (i : Fin 3) : velocity i = speed i := by
  have ht := transverse i
  have hp := root33_bounds.1
  unfold root33 at hp
  unfold velocity arm base
  rw [div_eq_iff ht]
  fin_cases i <;> idx <;> unfold root33 <;> phs <;> field_simp <;> xy <;> ring_nf <;> norm_num <;> nlinarith [show R^3=R*3 by rw [pow_succ,Rsq]; ring]

lemma velocity_sign : velocity 0 < 0 ∧ 0 < velocity 1 ∧ velocity 1 < velocity 2 := by
  have hp := root33_bounds.1
  simp only [velocity_eq]; change (11-5*root33)/22 < 0 ∧ 0 < 2*root33/(15+root33) ∧ 2*root33/(15+root33) < (root33-1)/(root33+1)
  have hpos : 0 < root33 := by linarith
  refine ⟨by linarith,by positivity,?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [root33_sq]

/-- Any one common `q,t` passing the seven mask tests defeats every three-coloring.
The isometry is `z ↦ q + exp(it) ζ z` on the previously certified spindle. -/
theorem spindle {U : Set ℂ} (q : ℂ) (t : ℝ) (hL : q ∈ U)
    (hJ : ∀ i, q + phase t * phase (jAng i) ∈ U)
    (hA : ∀ i, q + phase t * arm i ∈ U) (c : ℂ → Fin 3) : ¬ProperThree U c := by
  let F (z : ℂ) := q + phase t * (zeta*z)
  have hi : Isometry F := by
    refine Isometry.of_dist_eq fun x y => ?_
    simp [F,dist_eq_norm,← mul_sub,ze_unit]
  apply PosBoundary.no_three_site_image F hi _ c
  have j (i : Fin 3) (p : Fin 7) (eq : zeta * PosBoundary.site p = phase (jAng i)) : F (PosBoundary.site p) ∈ U := by
    simpa only [F,eq] using hJ i
  have a (i : Fin 3) (p : Fin 7) (eq : zeta * PosBoundary.site p = arm i) : F (PosBoundary.site p) ∈ U := by
    simpa only [F,eq] using hA i
  intro p; fin_cases p
  · apply j 1; change zeta*1=phase (sixth+sixth); rw [mul_one,ph_two]
  · apply j 2; change zeta*zeta=phase (-(sixth+sixth)); rw [ze_sq,ph_neg,ph_two]
  · apply j 0; change zeta*omega=phase Real.pi; rw [mul_comm,om_ze,ph_pi]
  · simpa [F,PosBoundary.site] using hL
  · apply a 0; unfold arm base; idx; phs
    change zeta*(1+eta*zeta) = omega-1 + eta*conj zeta
    rw [← ze_sq]; unfold zeta; ring
  · apply a 1; unfold arm base; idx; phs
    change zeta*(1-eta) = omega-1 + eta*conj omega
    have h : conj omega = -zeta := by apply Complex.ext <;> xy
    rw [h]; unfold zeta; ring
  · apply a 2; unfold arm base; idx; phs
    change zeta*(1+eta*(zeta-1)) = conj omega-1 + (⟨R*N/6,R/6⟩:ℂ)
    apply Complex.ext <;> xy <;> rad

end
end HNSel.Seam
