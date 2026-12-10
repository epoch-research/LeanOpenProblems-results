import Submission.HN.HN5.Slices
import Submission.HN.HN5.Pairing

/-! Near-unit annular profiles: area exclusion and cyclic palette disjointness. -/
noncomputable section
open MeasureTheory Measure Set Filter Topology Real HNProfile
open scoped ENNReal
namespace HN5.Rim
open Slices Reinsert PolarNull

def cylinder (L : ℝ) := angles.prod (radii L)
instance (L : ℝ) : IsFiniteMeasure (cylinder L) := by unfold cylinder; infer_instance

def sample (x : ℂ) (e : ℝ) (t : ℝ×ℝ) : ℂ := polarSample x 1 e t
@[fun_prop] theorem measurable_sample (x : ℂ) (e : ℝ) : Measurable (sample x e) := by
  unfold sample polarSample cis; fun_prop
@[fun_prop] theorem measurable_cis : Measurable cis := by unfold cis; fun_prop

def average (L : ℝ) (h : ℝ×ℝ → ℝ) (θ : ℝ) := ∫ s, h (θ,s) ∂radii L

private theorem unit_of_range {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hm : Measurable g) (hr : ∀ q, g q ∈ Icc 0 1) : UnitMass μ g := ⟨hm.aestronglyMeasurable, ae_of_all _ hr⟩
private theorem integ {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (hm : Measurable g) (hr : ∀ q, g q ∈ Icc 0 1) : Integrable g μ :=
  ((unit_of_range hm hr).memLp 1).integrable le_rfl
private theorem bd {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) : |u-v| ∈ Icc 0 1 :=
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hu.1,hv.2], by linarith [hu.2,hv.1]⟩⟩

private theorem radial_integral_limit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ρ : Measure Y} [IsFiniteMeasure ρ] {F : ℕ → X × Y → ℝ}
    (hm : ∀ n, Measurable (F n)) (hr : ∀ n q, F n q ∈ Icc 0 1)
    (hs : ∀ y, Tendsto (fun n ↦ ∫ x, F n (x,y) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, F n p ∂μ.prod ρ) atTop (𝓝 0) := by
  simp only [integral_prod_symm _ (integ (hm _) (hr _))]
  have h (n) : Measurable (fun y ↦ ∫ x, F n (x,y) ∂μ) :=
    (hm n).stronglyMeasurable.integral_prod_left'.measurable
  have b (n) (y) : ‖∫ x, F n (x,y) ∂μ‖ ≤ μ.real univ := calc
    _ = ∫ x, F n (x,y) ∂μ := Real.norm_of_nonneg (integral_nonneg fun x ↦ (hr n (x,y)).1)
    _ ≤ ∫ _x, (1:ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hr n (x,y)).1) (integrable_const _) (ae_of_all _ fun x ↦ (hr n (x,y)).2)
    _ = _ := by simp
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ : Y ↦ μ.real univ)
    (f := fun _ ↦ (0:ℝ)) (F := fun n y ↦ ∫ x, F n (x,y) ∂μ) (fun n ↦ (h n).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ ae_of_all _ (b n)) (ae_of_all _ hs)

private def twist : (ℝ×ℝ)×ℝ ≃ᵐ (ℝ×ℝ)×ℝ :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
private theorem twist_apply (x : (ℝ×ℝ)×ℝ) : twist x = ((x.1.1,x.2),x.1.2) := rfl
private theorem twist_preserving (μ ρ ν : Measure ℝ) [SFinite μ] [SFinite ρ] [SFinite ν] :
    MeasurePreserving twist ((μ.prod ρ).prod ν) ((μ.prod ν).prod ρ) :=
  ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ρ) (ν := ν))).comp (measurePreserving_prodAssoc μ ρ ν))

theorem strong_twoSum (L : ℝ) {xn : ℕ → ℂ} {x : ℂ} {e : ℕ → ℝ}
    (hx : Tendsto xn atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    {w : ℂ → ℝ} (hw : Measurable w) (hr : ∀ z, w z ∈ Icc 0 1) :
    Tendsto (fun n ↦ ∫ z : (ℝ×ℝ)×ℝ, |w (sample (xn n) (e n) z.1 + cis z.2) - w (x+cis z.1.1+cis z.2)| ∂(cylinder L).prod angles) atTop (𝓝 0) := by
  let F (n) (z : (ℝ×ℝ)×ℝ) := |w (pairSample (xn n,1+e n*z.2) z.1) - w (pairSample (x,1) z.1)|
  have hm (n) : Measurable (F n) := by dsimp [F,pairSample]; fun_prop
  have hs (s : ℝ) : Tendsto (fun n ↦ ∫ u, F n (u,s) ∂angles.prod angles) atTop (𝓝 0) := by
    have hh : angles.prod angles ≤ volume := by rw [angles, Measure.prod_restrict, ← Measure.volume_eq_prod]; exact Measure.restrict_le_self
    have hp : Tendsto (fun n ↦ (1:ℝ)+e n*s) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (he.mul_const s))
    have lim := (pair_stability x hh hw hr).comp (hx.prodMk_nhds hp)
    simpa only [Function.comp_def,F] using lim
  have h := radial_integral_limit (μ := angles.prod angles) (ρ := radii L) hm (fun n u ↦ bd (hr _) (hr _)) hs
  have eq (n) := (twist_preserving angles (radii L) angles).integral_comp' (F n)
  simp_rw [← eq] at h
  simpa only [F, twist_apply, pairSample, sample, polarSample, cylinder, Complex.ofReal_one, one_mul] using h

theorem strong_U (L : ℝ) {y : ℕ → ℂ} {e : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) {w : ℝ → ℝ} (hw : Measurable w) (hr : ∀ z, w z ∈ Icc 0 1) :
    Tendsto (fun n ↦ ∫ z, |w (U (y n) (1+e n * z.2) z.1) - w (z.1+π/3)| ∂cylinder L) atTop (𝓝 0) := by
  apply radial_integral_limit (μ := angles) (ρ := radii L)
  · intro n
    have H : Measurable (fun q : ℝ×ℝ ↦ ((y n,1+e n*q.2),q.1)) := by fun_prop
    exact ((hw.comp (measurable_U.comp H)).sub (hw.comp (measurable_fst.add measurable_const))).abs
  · exact fun n u ↦ bd (hr _) (hr _)
  · intro s
    have hp : Tendsto (fun n ↦ (1:ℝ)+e n*s) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (he.mul_const s))
    have lim := (U_stability (μ := angles) Measure.restrict_le_self hw hr).comp (hy.prodMk_nhds hp)
    simpa only [Function.comp_def] using lim

/-- At almost every ordered unit pair, a positive radial hue marginal
excludes that hue from its two-sum. Works for Borel sub-indicators. -/
theorem area_exclusion (L : ℝ) {xn : ℕ → ℂ} {x : ℂ} {e : ℕ → ℝ}
    (hx : Tendsto xn atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    {w : ℂ → ℝ} (hw : Measurable w) (hr : ∀ z, w z ∈ Icc 0 1)
    (indep : ∀ z u : ℂ, ‖u‖ = 1 → w z * w (z+u) = 0)
    {h : ℝ × ℝ → ℝ} (hh : UnitMass (cylinder L) h)
    (ht : Tests (cylinder L) (fun n t ↦ w (sample (xn n) (e n) t)) h) :
    ∀ᵐ p ∂angles.prod angles, average L h p.1 * w (x + cis p.1 + cis p.2) = 0 := by
  refine Pairing.annular_pairing_unitMass (μ := angles) (ν := angles) (ρ := radii L)
    (Bn := fun n (q : (ℝ×ℝ)×ℝ) ↦ w (sample (xn n) (e n) q.1 + cis q.2))
    (B := fun q ↦ w (x+cis q.1+cis q.2)) ht ?_ hh ?_ ?_ (strong_twoSum L hx he hw hr) ?_
  · exact fun n ↦ unit_of_range (hw.comp (measurable_sample _ _)) (fun t ↦ hr _)
  · exact fun n ↦ unit_of_range (hw.comp (((measurable_sample _ _).comp measurable_fst).add (measurable_cis.comp measurable_snd))) (fun t ↦ hr _)
  · exact unit_of_range (by fun_prop) (fun t ↦ hr _)
  · exact fun n ↦ ae_of_all _ fun t ↦ indep _ _ (norm_cis _)

@[fun_prop] theorem measurable_wrap (a : ℝ) : Measurable (wrap a) := by
  have h : wrap a = fun t ↦ a+2*π-Int.fract ((a+2*π-t)/(2*π))*(2*π) := funext (toIocMod_eq_sub_fract_mul two_pi_pos a)
  rw [h]; fun_prop

private theorem eventually_small (L : ℝ) {xn : ℕ → ℂ} {x : ℂ} {e : ℕ → ℝ}
    (hx : Tendsto xn atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-L) L, Small (xn n - x) (1 + e n*s) := by
  have H : Tendsto (fun n ↦ ‖xn n-x‖+|e n| * L) atTop (𝓝 0) := by
    simpa using ((hx.sub (tendsto_const_nhds (x := x))).norm.add (he.abs.mul_const L))
  filter_upwards [H.eventually_lt_const zero_lt_one] with n hn
  intro s hs; simp only [Reinsert.Small, add_sub_cancel_left, abs_mul]
  calc _ ≤ ‖xn n-x‖ + |e n| * L := by gcongr; exact abs_le.mpr hs
       _ < _ := hn

/-- Reinsert ANY compatible one-angle Borel test into this annular sequence. For example the
inserted test may be the indicator of a positive marginal from a different sequence of centers
converging to the same `x`. The right-hand angle is wrapped into `(-π,π]`. -/
theorem adjacent_exclusion (L : ℝ) {xn : ℕ → ℂ} {x : ℂ} {e : ℕ → ℝ}
    (hx : Tendsto xn atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0)) (hne : ∀ n, e n ≠ 0)
    {w : ℂ → ℝ} (hw : Measurable w) (hr : ∀ z, w z ∈ Icc 0 1)
    {h : ℝ×ℝ → ℝ} (hh : UnitMass (cylinder L) h)
    (ht : Tests (cylinder L) (fun n t ↦ w (sample (xn n) (e n) t)) h)
    {g : ℝ → ℝ} (hg : Measurable g) (hgr : ∀ t, g t ∈ Icc 0 1)
    (ha : ∀ᵐ p ∂angles.prod angles, g p.1 * w (x+cis p.1+cis p.2) = 0) :
    ∀ᵐ t ∂angles, average L h t * g (wrap (-π) (t+π/3)) = 0 := by
  let G := fun t ↦ g (wrap (-π) t)
  have mG : Measurable G := hg.comp (measurable_wrap _)
  have rG (t) : G t ∈ Icc (0:ℝ) 1 := hgr _
  have hb : ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → G α * w (x+z) = 0 := by
    have hH := ae_all_wrapped (-π) (-π) (Q := fun a b ↦ g a * w (x+cis a+cis b) = 0)
      (by simpa only [angles, show -π + 2*π = π by ring] using ha)
    filter_upwards [hH] with z hz
    intro α β heq
    simpa only [G, periodic_wrap periodic_cis, add_assoc, heq] using hz α β heq
  have hμ : cylinder L ≪ volume := by
    unfold cylinder angles radii; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact Measure.absolutelyContinuous_restrict
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_small L hx he)
  let v := fun n : ℕ ↦ n+N
  have mv : StrictMono v := fun a b h ↦ Nat.add_lt_add_right h _
  have ey : Tendsto (fun n ↦ xn n - x) atTop (𝓝 0) := by simpa using hx.sub (tendsto_const_nhds (x := x))
  have lim := (strong_U L ey he mG rG).comp mv.tendsto_atTop
  let Gₙ := fun n (p : ℝ×ℝ) ↦ G (U (xn (v n)-x) (1+e (v n)*p.2) p.1)
  refine Pairing.scalar_pairing_unitMass (μ := angles) (ρ := radii L) (gn := Gₙ) (p := fun t ↦ G (t+π/3))
    (ht.subseq mv) ?_ hh ?_ ?_ (by simpa only [cylinder, Gₙ, Function.comp_def] using lim) ?_
  · exact fun n ↦ unit_of_range (hw.comp (measurable_sample _ _)) (fun _ ↦ hr _)
  · intro n
    have H : Measurable (fun q : ℝ×ℝ ↦ ((xn (v n)-x,1+e (v n)*q.2),q.1)) := by fun_prop
    exact unit_of_range (mG.comp (measurable_U.comp H)) (fun _ ↦ rG _)
  · exact unit_of_range (mG.comp (measurable_id.add measurable_const)) (fun _ ↦ rG _)
  · intro n
    have hm := (quasiMeasurePreserving_polarSample (xn (v n)-x) 1 (hne (v n)) hμ).tendsto_ae hb
    have hs : ∀ᵐ p ∂cylinder L, p.2 ∈ Icc (-L) L := quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hm,hs] with p hp hsp
    have hinside := hN (v n) (Nat.le_add_left _ _) p.2 hsp
    have hblock := hp _ _ (hinside.cis_U_add_cis_V p.1)
    have heq : x + polarSample (xn (v n)-x) 1 (e (v n)) p = sample (xn (v n)) (e (v n)) p := by
      unfold sample polarSample; abel
    simp only [Gₙ, Function.comp_apply]; rw [mul_comm]; rwa [heq] at hblock

end HN5.Rim
