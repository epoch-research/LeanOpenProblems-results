import Submission.E101.Model.RefitLab
import Submission.E101.Model.GaugeChartFrame

/-! # From identified Dirac marginal to a forbidden dyadic refit -/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory Filter Set Radial E101.Bundle
open scoped Topology
noncomputable section
namespace Refit
variable {Ω E : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [AddCommGroup E] [Module ℝ E]
  {r : ℕ} {F : ProfileFrame Ω r} {z : Ω} {u : Coeff r} {J : E →ₗ[ℝ] Coeff r} {N s : ℕ → ℕ}

/-- An actual new lab coefficient at each scale, not a locally adjustable correction. -/
theorem eventually_refits (c : ∀ n, Choice F z u J (N n)) (A : ℕ → E)
    (lim : TendstoInMeasure area (fun n q => localCoeff F z (N (s n)) (c (s n)).coeff q -
      F.T (root (N (s n)) q) z (J (A (s n)))) atTop (fun _ => 0)) :
    ∀ᶠ n in atTop, Fits F z u J (N (s n)) ((c (s n)).radius/2) ((c (s n)).poly + (c (s n)).radius • A (s n)) := by
  let err n (g : Cell) := ‖F.T g z (c (s n)).coeff - F.T g z (J (A (s n)))‖
  let bad n := {q | 1/2 ≤ err n (root (N (s n)) q)}
  have hbad n : MeasurableSet (bad n) := measurableSet_le measurable_const ((measurable_of_countable (err n)).comp (measurable_cell _))
  have small := (tendstoInMeasure_iff_measureReal_norm.mp lim (1/2) (by norm_num)).eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)
  simp only [sub_zero] at small
  filter_upwards [small] with n hn
  change area.real (bad n) < 1/4 at hn
  let k := s n
  have eq : {q | ‖F.T (root (N k) q) z (u-J ((c k).poly+(c k).radius • A k))‖ < (c k).radius/2} = (bad n)ᶜ := by
    ext q; change ‖F.T (root (N k) q) z (u-J ((c k).poly+(c k).radius • A k))‖ < (c k).radius/2 ↔ ¬ ((1:ℝ)/2 ≤ err n (root (N k) q))
    rw [(c k).residual,norm_smul,Real.norm_of_nonneg (c k).pos.le,not_le,div_eq_mul_inv,mul_lt_mul_iff_right₀ (c k).pos]; norm_num [err,k]
  unfold Fits; rw [eq,probReal_compl_eq_one_sub (hbad n)]; linarith

variable {b : ℕ} {C : Set (ℝ × Coeff b)} (I : LinearChart Ω (Poly C) (Coeff r))
  {κ : Kernel Plane (Ω × Probed r)} [IsMarkovKernel κ] {X : Ω → Code} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The minimal fits and identification cannot coexist on this path, for *any* adaptive `P`. -/
theorem not_onGraph (pos : ∀ n, 0 < N n) (grow : Tendsto (fun n => (N (s n) : ℝ)) atTop atTop)
    (c : ∀ n, Choice F z u (I.map z) (N n))
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n).coeff) s κ tag (tests I))
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ)
    (cov : ∀ g : Cell, ∀ A, I.map (g +ᵥ z) (GaugePoly.shift C (g.1,g.2) A) = F.T g z (I.map z A))
    (P : Poly C) : ¬ OnGraph I κ P := by
  intro graph
  have lim := lab_inMeasure I pos grow pass base graph cov
  obtain ⟨n,refit⟩ := (eventually_refits c (fun k => labPoly P (1/N k)) lim).exists
  exact (c (s n)).not_half _ refit

end Refit
namespace GaugeField
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

/-- Use only the projected identity; the crossing tags need not be functions of the graph point. -/
theorem onGraph_of_dirac {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}
    (marg : HasConstantMarginal G.constantChart κ K) (P : S.E)
    (field : ∀ᵐ q ∂volume, K q = Measure.dirac (finite (P.val.eval q))) : Refit.OnGraph G.toLinearChart κ P := by
  filter_upwards [marg,field] with q hq hfield
  let H := {t : Ω × Fiber (Coeff r) | t.2 = finite (G.map t.1 (Refit.target P q))}
  have mH : MeasurableSet H := measurableSet_eq_fun measurable_snd ((continuous_finite.measurable.comp (G.meas _)).comp measurable_fst)
  have mproj : Measurable (localPair (Ω := Ω) (r := r)) := measurable_fst.prodMk measurable_snd.fst
  apply ae_of_ae_map (p := (· ∈ H)) mproj.aemeasurable
  change ∀ᵐ t ∂(κ q).map (fun u => (u.1,u.2.1)), t ∈ H
  have ins : Measurable (fun z : Ω => (z,finite (P.val.eval q))) := measurable_id.prodMk measurable_const
  rw [hq,hfield,Measure.prod_dirac,Measure.map_map (measurable_fst.prodMk G.constantChart.measurable_put) ins]
  apply (ae_map_iff (p := (· ∈ H)) ((measurable_fst.prodMk G.constantChart.measurable_put).comp ins).aemeasurable mH).mpr
  apply ae_of_all; intro z
  change G.constantChart.put z (finite (P.val.eval q)) = finite (G.map z (Refit.target P q))
  simp [constantChart,constChart,Refit.target]

end GaugeField
end
end E101.Model
