import Submission.HN.HNDraft.Contact
import Submission.HN.HN13Limit
import Submission.HN.HN12.CycleShapes

/-! Interface of physical tangent graphs with the same partition's annular
Radon palette. All angular measures and scores here are unnormalized. -/
noncomputable section
namespace HNPhysical
open HNProfile HNFlat MeasureTheory Filter Set Metric
open scoped Topology

lemma ang_eq_ioc : ang = HN13Limit.ang := restrict_Ioo_eq_restrict_Ioc

lemma field_eq_u (S : Set ℂ) (r : ℝ) (a : ℂ) : field S r a = HN13Physical.u a r S := by
  funext z
  by_cases h : z ∈ B <;> by_cases h' : HN13Physical.rootPoint a r z ∈ S <;>
    simp only [B] at h <;> simp only [HN13Physical.rootPoint] at h' <;>
    simp [field,zoom,HN13Physical.u,HN13Physical.rootPoint,Complex.real_smul,B,h,h']

lemma u_independent {c : ℂ → Fin 5} (R : Regions c) (hi : ∀ x y, ‖x-y‖ = 1 → c x ≠ c y)
    (i : Fin 5) : HN13Physical.UnitIndependent (R.S i) := fun _ hx _ hy ↦ R.indep hi i hx hy

lemma rad_eq_flat (f : ℂ → ℝ) (θ r : ℝ) : rad f θ r = HN13Marginal.flat f θ r :=
  (HN13Marginal.flat_eq_integral_plus f θ r).symm

lemma score_eq_fullFlat {f g : ℂ → ℝ} (hf : BddDisk f) (θ : ℝ) :
    score f g θ = ∫ r, HN13Marginal.flat f θ r * HN13Marginal.flat g θ r := by
  simp only [score_full hf,rad_eq_flat]

namespace ContactRoot
variable {c : ℂ → Fin 5} {R : Regions c} {err : ℝ} (D : ContactRoot R err)

lemma diskProfile (i : Fin 5) : HN13Marginal.DiskProfile (D.q.f i) :=
  ⟨(D.q.bdd i).meas, fun z hz ↦ by_contra fun h ↦ hz ((D.q.bdd i).zero z h), (D.q.bdd i).range⟩

lemma u_tests (i : Fin 5) : Tests Bμ (fun n ↦ HN13Physical.u (D.a n) (D.r n) (R.S i)) (D.q.f i) := by
  simpa only [field_eq_u] using D.diskTests i

lemma u_subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) (i : Fin 5) :
    Tests Bμ (fun n ↦ HN13Physical.u (D.a (φ n)) (D.r (φ n)) (R.S i)) (D.q.f i) :=
  fun v hv ↦ (D.u_tests i v hv).comp hφ.tendsto_atTop

lemma fullMass_pos {i j : Fin 5} (h : D.graph.Adj i j) : 0 < ∫ z, D.q.f i z := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) ((D.q.bdd i).zero)]
  exact (mass_pos_iff D.q i).mp (D.mass_pos h)

/-- The ordinary palette conditions in `HN13Limit.palette_radon` and a list
size cap give an `HNShape.Trace` for the exact graph of this disk tangent. -/
theorem trace_of_radon {P : ℝ → Finset (Fin 5)}
    (hcap : ∀ᵐ θ ∂HN13Limit.ang, (P θ).card ≤ 2)
    (hRad : ∀ᵐ θ ∂HN13Limit.ang, (P θ).Nonempty ∧
      (∀ i, P θ ⊆ {i} → (∫ z, D.q.f i z) = 0) ∧
      ∀ i j, P θ ⊆ {i,j} →
        (∫ s, HN13Marginal.flat (D.q.f i) θ s * HN13Marginal.flat (D.q.f j) θ s) = 0) :
    HNShape.Trace HN13Limit.ang D.graph P err := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hRad, hcap] with θ h hc using ⟨Finset.card_pos.mpr h.1,hc⟩
  · intro i j hij
    filter_upwards [hRad] with θ h eq
    exact (D.fullMass_pos hij).ne' (h.2.1 i eq.le)
  · intro i j hij
    have hle : {θ | P θ = {i,j}} ≤ᵐ[HN13Limit.ang] {θ | score (D.q.f i) (D.q.f j) θ ≤ D.t} := by
      filter_upwards [hRad] with θ hθ h
      change P θ = {i,j} at h
      change score _ _ θ ≤ D.t
      rw [score_eq_fullFlat (D.q.bdd i),hθ.2.2 i j h.le]
      exact D.t_pos.le
    rw [← ang_eq_ioc] at hle ⊢
    exact (ENNReal.toReal_mono (measure_ne_top ang _) (measure_mono_ae hle)).trans (D.bad_normals hij).le

/-- Allows the physically periodic, Borel palette to differ from the literal
radial list on a null set of angles. All assertions concern one fixed tuple H. -/
theorem trace_of_orth {P : ℝ → Finset (Fin 5)} {H : Fin 5 → ℝ × ℝ → ℝ}
    (heq : P =ᵐ[HN13Limit.ang] HN13Limit.palette HN13Limit.rad H)
    (hcap : ∀ᵐ θ ∂HN13Limit.ang, (P θ).card ≤ 2)
    (hm : ∀ i, UnitMass (HN13Physical.cylinder 2) (H i))
    (hsum : ∀ᵐ p ∂HN13Physical.cylinder 2, ∑ i, H i p = 1)
    (horth : ∀ i, ∀ᵐ p ∂HN13Physical.cylinder 2, H i p * HN13Marginal.flat (D.q.f i) p.1 p.2 = 0) :
    HNShape.Trace HN13Limit.ang D.graph P err := by
  apply D.trace_of_radon hcap
  have h := HN13Limit.palette_radon (μ := HN13Limit.ang) D.diskProfile
    (fun i ↦ memLp_one_iff_integrable.mp ((hm i).memLp 1)) (fun i ↦ (hm i).range.mono (fun _ hv ↦ hv.1)) hsum horth
  filter_upwards [heq,h] with θ he hr
  rw [he]
  exact ⟨hr.1, hr.2.1, fun i j hs ↦ hr.2.2 i j (by simpa only [Finset.subset_iff,Finset.mem_insert,Finset.mem_singleton] using hs)⟩

end ContactRoot
end HNPhysical
