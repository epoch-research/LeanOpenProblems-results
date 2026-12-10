import Submission.HN.P2Analytic.Law
import Submission.HN.P2Analytic.Sample

/-! # The Koopman operators and the ordinary-translation-continuous factor
Neither translations nor rotations of the configurations need be continuous in the
motion parameter. We only use the continuity in `L²` of the *projected* fields.
-/

noncomputable section
namespace P2Analytic
open MeasureTheory Filter Set
open scoped RealInnerProductSpace

variable {k : ℕ}
/-- The real Hilbert space of the invariant coloring law. -/
abbrev H (c : ℂ → Fin k) := Lp ℝ 2 (law c)

/-- Pullback on real `L²` by a measure-preserving measurable equivalence. -/
def koop {α : Type*} [MeasurableSpace α] {μ : Measure α} (e : α ≃ᵐ α)
    (he : MeasurePreserving e μ μ) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e he) (by
    intro g
    refine ⟨Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he) g, ?_⟩
    change Lp.compMeasurePreserving e he _ = g
    rw [← Lp.compMeasurePreserving_comp_apply]; simp)

lemma koop_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} (e : α ≃ᵐ α)
    (he : MeasurePreserving e μ μ) (g : Lp ℝ 2 μ) : koop e he g = Lp.compMeasurePreserving e he g := rfl

/-- Translation of the observables, by configuration pullback. -/
def U (c : ℂ → Fin k) (z : ℂ) : H c ≃ₗᵢ[ℝ] H c :=
  koop (SHomeomorph z).toMeasurableEquiv (measurePreserving_S c z)

/-- Rotation of the observables; the inverse configuration rotation gives the
left action with the same convention as `U`. -/
def R (c : ℂ → Fin k) (u : Circle) : H c ≃ₗᵢ[ℝ] H c :=
  koop (THomeomorph u⁻¹).toMeasurableEquiv (measurePreserving_T c u⁻¹)

lemma U_apply (c : ℂ → Fin k) (z : ℂ) (f : H c) :
    U c z f = Lp.compMeasurePreserving (S z) (measurePreserving_S c z) f := rfl

lemma R_apply (c : ℂ → Fin k) (u : Circle) (f : H c) :
    R c u f = Lp.compMeasurePreserving (T u⁻¹) (measurePreserving_T c u⁻¹) f := rfl

private lemma pullCongr {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → X}
    {ha : MeasurePreserving a μ μ} {hb : MeasurePreserving b μ μ} (hab : ∀ x, a x = b x) (f : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving a ha f = Lp.compMeasurePreserving b hb f := by
  cases funext hab
  rfl

lemma U_zero (c : ℂ → Fin k) (f : H c) : U c 0 f = f :=
  (pullCongr (b := id) (hb := .id (law c)) S_zero f).trans (Lp.compMeasurePreserving_id_apply f)

lemma U_add (c : ℂ → Fin k) (z w : ℂ) (f : H c) : U c (z+w) f = U c z (U c w f) := by
  simp only [U_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact pullCongr (fun ω ↦ by rw [add_comm]; exact S_add w z ω) f

lemma R_one (c : ℂ → Fin k) (f : H c) : R c 1 f = f := by
  rw [R_apply]
  apply Eq.trans _ (Lp.compMeasurePreserving_id_apply f)
  exact pullCongr (fun ω ↦ by simp) f

lemma R_mul (c : ℂ → Fin k) (u v : Circle) (f : H c) : R c (u*v) f = R c u (R c v f) := by
  simp only [R_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact pullCongr (fun ω ↦ by simp [T_mul]) f

lemma R_U (c : ℂ → Fin k) (u : Circle) (z : ℂ) (f : H c) :
    R c u (U c z f) = U c ((u:ℂ)*z) (R c u f) := by
  simp only [U_apply, R_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact pullCongr (fun ω ↦ by simp [T_S]) f

lemma U_ae (c : ℂ → Fin k) (z : ℂ) (f : H c) :
    (U c z f : H c) =ᵐ[law c] fun ω ↦ f (S z ω) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_S c z)

lemma U_pull_ae (c : ℂ → Fin k) (z : ℂ) {p : Ω k → Prop} (hp : ∀ᵐ ω ∂law c, p ω) :
    ∀ᵐ ω ∂law c, p (S z ω) :=
  (measurePreserving_S c z).quasiMeasurePreserving.tendsto_ae hp

lemma U_negPart (c : ℂ → Fin k) (z : ℂ) (f : H c) :
    U c z (Lp.negPart f) = Lp.negPart (U c z f) := by
  apply Lp.ext
  filter_upwards [U_ae c z (Lp.negPart f), U_ae c z f,
    U_pull_ae c z (Lp.coeFn_negPart_eq_max f), Lp.coeFn_negPart_eq_max (U c z f)] with ω h1 h2 h3 h4
  rw [h1, h4, h2]
  exact h3

/-- One-site hue indicators at the origin. -/
def colorVector (c : ℂ → Fin k) (i : Fin k) : H c :=
  let E : Set (Ω k) := {ω | ω 0 = i}
  indicatorConstLp 2 (s := E) (measurableSet_eq_fun (measurable_eval 0) measurable_const)
    (measure_ne_top (law c) E) (1 : ℝ)

lemma colorVector_ae (c : ℂ → Fin k) (i : Fin k) :
    (colorVector c i : H c) =ᵐ[law c] fun ω ↦ if ω 0 = i then (1:ℝ) else 0 := by
  unfold colorVector
  apply Filter.EventuallyEq.trans indicatorConstLp_coeFn
  filter_upwards with ω
  classical
  by_cases hi : ω 0 = i <;> simp [Set.indicator, hi]

lemma U_colorVector_ae (c : ℂ → Fin k) (z : ℂ) (i : Fin k) :
    (U c z (colorVector c i) : H c) =ᵐ[law c] fun ω ↦ if ω z = i then (1:ℝ) else 0 := by
  filter_upwards [U_ae c z (colorVector c i), U_pull_ae c z (colorVector_ae c i)] with ω h h'
  simpa using h.trans h'

lemma R_colorVector (c : ℂ → Fin k) (u : Circle) (i : Fin k) :
    R c u (colorVector c i) = colorVector c i := by
  rw [R_apply]
  apply Lp.ext
  have h := (colorVector_ae c i).comp_tendsto (measurePreserving_T c u⁻¹).quasiMeasurePreserving.tendsto_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (colorVector c i) (measurePreserving_T c u⁻¹),
    h, colorVector_ae c i] with ω h₁ h₂ h₃
  exact h₁.trans (h₂.trans (by simpa [Function.comp_apply] using h₃.symm))

lemma sum_colorVector (c : ℂ → Fin k) : ∑ i, colorVector c i = Lp.const 2 (law c) (1 : ℝ) := by
  apply Lp.ext
  have hall : ∀ᵐ ω ∂law c, ∀ i, colorVector c i ω = if ω 0 = i then 1 else 0 :=
    ae_all_iff.mpr (colorVector_ae c)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (colorVector c), hall,
    Lp.coeFn_const 2 (law c) (1:ℝ)] with ω hs he hc
  simp only [hs, hc, he]
  simp

lemma U_const (c : ℂ → Fin k) (z : ℂ) (b : ℝ) :
    U c z (Lp.const 2 (law c) b) = Lp.const 2 (law c) b := by
  apply Lp.ext
  exact (U_ae c z _).trans (((Lp.coeFn_const 2 (law c) b).comp_tendsto
    (measurePreserving_S c z).quasiMeasurePreserving.tendsto_ae).trans (Lp.coeFn_const 2 (law c) b).symm)

lemma inner_colorVector_unit (c : ℂ → Fin k) (hc : ∀ x y, ‖x - y‖ = 1 → c x ≠ c y)
    (z : ℂ) (hz : ‖z‖ = 1) (i : Fin k) :
    ⟪U c z (colorVector c i), colorVector c i⟫ = 0 := by
  rw [L2.inner_def]
  apply Eq.trans _ (show (∫ _ : Ω k, (0:ℝ) ∂law c) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [U_colorVector_ae c z i, colorVector_ae c i, ae_ne_zero_of_norm_eq_one c hc z hz] with ω hu he hne
  rw [Real.inner_apply, hu, he]
  split_ifs <;> simp_all

private theorem nonneg_starProjection {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : ClosedSubmodule ℝ (Lp ℝ 2 μ)) (hk : ∀ f ∈ K, Lp.negPart f ∈ K)
    (f : Lp ℝ 2 μ) (hf : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    ∀ᵐ ω ∂μ, 0 ≤ K.toSubmodule.starProjection f ω := by
  let p := K.toSubmodule.starProjection f
  let n := Lp.negPart p
  have hn : n ∈ K := hk _ (K.toSubmodule.starProjection_apply_mem f)
  have hort : ⟪f,n⟫ - ⟪p,n⟫ = 0 := (inner_sub_left ..).symm.trans
    (K.toSubmodule.starProjection_inner_eq_zero f n hn)
  have hnfun : ∀ᵐ ω ∂μ, n ω = max (-p ω) 0 := Lp.coeFn_negPart_eq_max p
  have hfn : 0 ≤ ⟪f,n⟫ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hnfun, hf] with ω hnf hff using by
      simpa only [Pi.zero_apply, Real.inner_apply, hnf] using mul_nonneg hff (le_max_right (-p ω) 0)
  have hpn : ⟪p,n⟫ = -⟪n,n⟫ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hnfun] with ω hnf
    simp only [Real.inner_apply, hnf]
    rcases le_or_gt 0 (p ω) with h | h
    · simp [max_eq_right (neg_nonpos.mpr h)]
    · rw [max_eq_left (neg_nonneg.mpr h.le)]; ring
  rw [hpn, real_inner_self_eq_norm_sq] at hort
  have hn0 : n = 0 := norm_eq_zero.mp (by nlinarith)
  have hvanish : (n : α → ℝ) =ᵐ[μ] 0 := by rw [hn0]; exact Lp.coeFn_zero _ _ _
  filter_upwards [hnfun, hvanish] with ω hnf hz
  change n ω = 0 at hz
  have := le_max_left (-p ω) 0
  change 0 ≤ p ω
  linarith

/-- Only off-diagonal kernel equality for color indicators is needed. The Hilbert radial
split gives `hkern` for the closed subspace `K` of ordinary-translation-continuous vectors. -/
theorem measurable_coloring_of_continuous_kernel {k : ℕ} [NeZero k] (c : ℂ → Fin k)
    (hc : ∀ x y, ‖x - y‖ = 1 → c x ≠ c y) (K : ClosedSubmodule ℝ (H c))
    (hK : ∀ f : H c, f ∈ K ↔ Continuous (fun z ↦ U c z f))
    (hkern : ∀ (i : Fin k) (u : Circle),
      ⟪U c (u : ℂ) (K.toSubmodule.starProjection (colorVector c i)), K.toSubmodule.starProjection (colorVector c i)⟫ =
        ⟪U c (u : ℂ) (colorVector c i), colorVector c i⟫) :
    ∃ d : ℂ → Fin k, AEMeasurable d volume ∧ ∀ x y, ‖x - y‖ = 1 → d x ≠ d y := by
  let P := K.toSubmodule.starProjection
  let p (i : Fin k) := P (colorVector c i)
  have hcont (i : Fin k) : Continuous (fun z ↦ U c z (p i)) := (hK _).mp (K.toSubmodule.starProjection_apply_mem _)
  have hneg : ∀ f ∈ K, Lp.negPart f ∈ K := by
    intro f hf
    apply (hK _).mpr
    exact (Lp.continuous_negPart.comp ((hK f).mp hf)).congr fun z ↦ (U_negPart c z f).symm
  have hpos (i : Fin k) : ∀ᵐ ω ∂law c, 0 ≤ p i ω := by
    apply nonneg_starProjection K hneg
    filter_upwards [colorVector_ae c i] with ω h using by rw [h]; split <;> norm_num
  have hone : Lp.const 2 (law c) (1:ℝ) ∈ K := (hK _).mpr
    ((continuous_const : Continuous (fun _ : ℂ ↦ Lp.const 2 (law c) (1:ℝ))).congr fun z ↦ (U_const c z 1).symm)
  have hsum (z : ℂ) : (∑ i, U c z (p i)) = Lp.const 2 (law c) (1:ℝ) := by
    rw [← map_sum, show (∑ i, p i) = P (∑ i, colorVector c i) from (map_sum P (colorVector c) Finset.univ).symm,
      sum_colorVector, show P _ = _ from Submodule.starProjection_eq_self_iff.mpr hone, U_const]
  apply exists_proper_AEMeasurable_of_L2 (fun i z ↦ U c z (p i)) hcont
  · intro z
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ U c z (p i)), Lp.coeFn_const 2 (law c) (1:ℝ)] with ω hs he
    rw [hsum] at hs
    change _ = (1:ℝ) at he
    by_contra! h
    have hnon := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ h i)
    linarith
  · intro z u
    apply ae_all_iff.mpr
    intro i
    have hinner : ⟪U c (u : ℂ) (p i), p i⟫ = 0 := (hkern i u).trans (inner_colorVector_unit c hc u (Circle.norm_coe u) i)
    have hup : ∀ᵐ ω ∂law c, 0 ≤ U c (u:ℂ) (p i) ω := by
      filter_upwards [U_ae c u (p i), U_pull_ae c u (hpos i)] with ω h h0 using h ▸ h0
    have hprod : 0 ≤ᵐ[law c] fun ω ↦ ⟪U c (u : ℂ) (p i) ω, p i ω⟫ := by
      filter_upwards [hpos i, hup] with ω hp hu using (Real.inner_apply ..).symm ▸ mul_nonneg hu hp
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hprod (L2.integrable_inner ..)).mp
      ((L2.inner_def ..).symm.trans hinner)
    filter_upwards [U_ae c z (p i), U_ae c z (U c (u:ℂ) (p i)), U_pull_ae c z hzero] with ω h₁ h₂ h₃
    change ⟪U c (u:ℂ) (p i) (S z ω), p i (S z ω)⟫ = 0 at h₃
    rw [U_add, h₂, h₁]
    rw [Real.inner_apply] at h₃
    intro ⟨hp, hq⟩
    exact (mul_pos hq hp).ne' h₃

end P2Analytic
