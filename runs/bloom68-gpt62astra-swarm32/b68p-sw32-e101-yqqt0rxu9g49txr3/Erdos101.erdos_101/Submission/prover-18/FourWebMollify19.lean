import FormalConjecturesUtil

/-! Mollifying plane-valued fields that have affine normal component on a.e. leaf. -/

noncomputable section
namespace E101FourWebMollify
open MeasureTheory Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution

abbrev Plane := ℝ × ℝ

def normal (m : ℝ) : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - m • ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] lemma normal_apply (m : ℝ) (x : Plane) : normal m x = x.2 - m*x.1 := rfl

def point (m s t : ℝ) : Plane := (t,s+m*t)

@[simp] lemma normal_point (m s t : ℝ) : normal m (point m s t) = s := by
  simp [normal_apply,point]

def AERuled (D : Set Plane) (m : ℝ) (F : Plane → Plane) : Prop :=
  ∃ U V : ℝ → ℝ, ∀ᵐ x : Plane ∂volume, x ∈ D →
    normal m (F x) = x.1 * U (normal m x) + V (normal m x)

def Ruled (D : Set Plane) (m : ℝ) (F : Plane → Plane) : Prop :=
  ∀ s, ∃ u v : ℝ, ∀ t, point m s t ∈ D → normal m (F (point m s t)) = t*u + v

def erode (D : Set Plane) (r : ℝ) : Set Plane := {x | ∃ a > r, ball x a ⊆ D}

lemma isOpen_erode (D : Set Plane) (r : ℝ) : IsOpen (erode D r) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨a,ha,hx⟩
  let d := (a-r)/2
  have hd : 0 < d := by dsimp [d]; linarith
  refine ⟨d,hd,?_⟩
  intro y hy
  refine ⟨r+d,by linarith,?_⟩
  intro z hz
  apply hx
  simp only [mem_ball] at hy hz ⊢
  have htriangle := dist_triangle z y x
  dsimp [d] at hy hz
  linarith

lemma convex_erode {D : Set Plane} (hD : Convex ℝ D) (r : ℝ) : Convex ℝ (erode D r) := by
  rintro x ⟨c,hc,hx⟩ y ⟨d,hd,hy⟩ a b ha hb hab
  refine ⟨min c d, lt_min hc hd, ?_⟩
  intro z hz
  let e := z - (a • x + b • y)
  have he : ‖e‖ < min c d := hz
  have hxe : x+e ∈ ball x c := by simpa [mem_ball,dist_eq_norm] using he.trans_le (min_le_left _ _)
  have hye : y+e ∈ ball y d := by simpa [mem_ball,dist_eq_norm] using he.trans_le (min_le_right _ _)
  convert hD (hx hxe) (hy hye) ha hb hab using 1
  simp [smul_add, ← add_smul, e, hab, add_add_add_comm]

variable {D : Set Plane} {F : Plane → Plane} {m : ℝ}

def moll (φ : ContDiffBump (0 : Plane)) (F : Plane → Plane) : Plane → Plane :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] F

lemma contDiff_moll (φ : ContDiffBump (0 : Plane)) (hF : LocallyIntegrable F volume) :
    ContDiff ℝ ∞ (moll φ F) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF

def weight (φ : ContDiffBump (0 : Plane)) (F : Plane → Plane) (m : ℝ) (x y : Plane) : ℝ :=
  φ.normed volume y * normal m (F (x-y))

private lemma integrable_vecWeight (φ : ContDiffBump (0 : Plane))
    (hF : LocallyIntegrable F volume) (x : Plane) :
    Integrable (fun y ↦ φ.normed volume y • F (x-y)) volume :=
  φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hF x

lemma integrable_weight (φ : ContDiffBump (0 : Plane)) (hF : LocallyIntegrable F volume)
    (m : ℝ) (x : Plane) : Integrable (weight φ F m x) volume := by
  unfold weight
  simpa only [map_smul, smul_eq_mul] using (normal m).integrable_comp (integrable_vecWeight φ hF x)

lemma normal_moll (φ : ContDiffBump (0 : Plane)) (hF : LocallyIntegrable F volume)
    (m : ℝ) (x : Plane) : normal m ((moll φ F) x) = ∫ y, weight φ F m x y := by
  rw [moll, convolution_def]
  trans ∫ y, normal m (φ.normed volume y • F (x-y))
  · exact ((normal m).integral_comp_comm (integrable_vecWeight φ hF x)).symm
  · simp [weight, smul_eq_mul]

private lemma sub_mem_of_support {φ : ContDiffBump (0 : Plane)} {x y : Plane}
    (hx : x ∈ erode D φ.rOut) (hy : φ.normed volume y ≠ 0) : x-y ∈ D := by
  rcases hx with ⟨a,ha,hx⟩
  have hy' : y ∈ ball (0 : Plane) φ.rOut := by rw [← φ.support_normed_eq (μ := volume)]; exact hy
  apply hx
  simpa [mem_ball,dist_eq_norm] using (show ‖y‖ < a by exact (by simpa using hy' : ‖y‖ < φ.rOut).trans ha)

lemma moll_interp (φ : ContDiffBump (0 : Plane)) (hF : LocallyIntegrable F volume)
    (hf : AERuled D m F) {s t t₀ t₁ : ℝ}
    (ht : point m s t ∈ erode D φ.rOut) (h₀ : point m s t₀ ∈ erode D φ.rOut)
    (h₁ : point m s t₁ ∈ erode D φ.rOut) :
    (t₁-t₀)*normal m (moll φ F (point m s t)) =
      (t-t₀)*normal m (moll φ F (point m s t₁)) +
      (t₁-t)*normal m (moll φ F (point m s t₀)) := by
  obtain ⟨U,V,hUV⟩ := hf
  have hshift (x : Plane) : ∀ᵐ y : Plane ∂volume, x-y ∈ D →
      normal m (F (x-y)) = (x-y).1*U (normal m (x-y)) + V (normal m (x-y)) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume x).tendsto_ae.eventually hUV
  simp only [normal_moll φ hF]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_congr_ae
    filter_upwards [hshift (point m s t),hshift (point m s t₁),hshift (point m s t₀)] with y h1 h2 h3
    by_cases hy : φ.normed volume y = 0
    · simp [weight,hy]
    have e1 := h1 (sub_mem_of_support ht hy)
    have e2 := h2 (sub_mem_of_support h₁ hy)
    have e3 := h3 (sub_mem_of_support h₀ hy)
    simp only [weight,e1,e2,e3,map_sub,normal_point,Prod.fst_sub]
    simp only [point]
    ring
  · exact (integrable_weight φ hF m _).const_mul _
  · exact (integrable_weight φ hF m _).const_mul _

/-- No regularity is required of the two original scalar leaf parameter functions. -/
lemma ruled_moll (φ : ContDiffBump (0 : Plane)) (hF : LocallyIntegrable F volume)
    (hf : AERuled D m F) : Ruled (erode D φ.rOut) m (moll φ F) := by
  classical
  intro s
  let good := fun t ↦ point m s t ∈ erode D φ.rOut
  let f := fun t ↦ normal m (moll φ F (point m s t))
  by_cases hn : ∃ t₀, good t₀
  · obtain ⟨t₀,h₀⟩ := hn
    by_cases h1 : ∃ t₁, good t₁ ∧ t₁ ≠ t₀
    · obtain ⟨t₁,h₁,hne⟩ := h1
      let u := (f t₁-f t₀)/(t₁-t₀)
      refine ⟨u, f t₀ - t₀*u, ?_⟩
      intro t ht
      have e := moll_interp φ hF hf ht h₀ h₁
      change (t₁-t₀)*f t = (t-t₀)*f t₁ + (t₁-t)*f t₀ at e
      change f t = _
      dsimp only [u]
      field_simp [sub_ne_zero.mpr hne]
      linarith only [e]
    · refine ⟨0,f t₀,?_⟩
      intro t ht
      have : t = t₀ := by by_contra hc; exact h1 ⟨t,ht,hc⟩
      subst t; simp [f]
  · exact ⟨0,0,fun t ht ↦ (hn ⟨t,ht⟩).elim⟩

/-- The a.e.-pointwise limit on an arbitrary measurable part of a finite-dimensional
model remains in the model. Restricting to the joint conull set avoids any assumption
of norm control on the *coefficients*. -/
lemma ae_closed_model {X V A : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (model : A →ₗ[ℝ] (X → V)) (c : ℕ → A) {D : Set X} {F : X → V}
    (h : ∀ᵐ x ∂μ, x ∈ D → Tendsto (fun n ↦ model (c n) x) atTop (𝓝 (F x))) :
    ∃ a, ∀ᵐ x ∂μ, x ∈ D → F x = model a x := by
  classical
  let T := {x ∈ D | Tendsto (fun n ↦ model (c n) x) atTop (𝓝 (F x))}
  let L : A →ₗ[ℝ] (T → V) := LinearMap.pi (fun x ↦ (LinearMap.proj x.val).comp model)
  have ht : Tendsto (fun n ↦ L (c n)) atTop (𝓝 fun x : T ↦ F (x : X)) :=
    tendsto_pi_nhds.mpr fun x ↦ x.2.2
  have hc : (fun x : T ↦ F (x : X)) ∈ LinearMap.range L :=
    L.range.closed_of_finiteDimensional.mem_of_tendsto ht
      (Eventually.of_forall fun n ↦ LinearMap.mem_range_self L (c n))
  obtain ⟨a,ha⟩ := hc
  refine ⟨a,?_⟩
  filter_upwards [h] with x hx hxD
  exact (congrFun ha (⟨x,hxD,hx hxD⟩ : T)).symm

def kernel (n : ℕ) : ContDiffBump (0 : Plane) :=
  let r : ℝ := 1/((n:ℝ)+1)
  have hr : 0 < r := by dsimp [r]; positivity
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

lemma ker_tendsto : Tendsto (fun n ↦ (kernel n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma ae_moll_tendsto (hF : LocallyIntegrable F volume) :
    ∀ᵐ x : Plane ∂volume, Tendsto (fun n ↦ moll (kernel n) F x) atTop (𝓝 (F x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ker_tendsto
    (K := 2) (Eventually.of_forall fun n ↦ by simp [kernel]; linarith) hF



lemma measurePreserving_point (m : ℝ) :
    MeasurePreserving (fun z : Plane ↦ point m z.1 z.2) volume volume := by
  let μ : Measure ℝ := volume
  have h : MeasurePreserving (fun z : Plane ↦ (z.1, z.2+m*z.1)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ y+m*x) (by unfold uncurry; fun_prop)
      (Eventually.of_forall fun _ ↦ map_add_right_eq_self μ _)
  exact h.comp Measure.measurePreserving_swap

lemma ae_leaf_params_unique {U V U' V' : ℝ → ℝ} (hD : IsOpen D)
    (he : ∀ᵐ x : Plane ∂volume, x ∈ D →
      x.1 * U (normal m x) + V (normal m x) = x.1 * U' (normal m x) + V' (normal m x)) :
    ∀ᵐ s : ℝ ∂volume, (∃ t, point m s t ∈ D) → U s = U' s ∧ V s = V' s := by
  have ha : ∀ᵐ s : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, point m s t ∈ D → t*U s+V s=t*U' s+V' s := by
    apply Measure.ae_ae_of_ae_prod (p := fun z : Plane ↦ point m z.1 z.2 ∈ D →
      z.2*U z.1+V z.1 = z.2*U' z.1+V' z.1)
    filter_upwards [(measurePreserving_point m).quasiMeasurePreserving.tendsto_ae.eventually he] with z hz
    simpa [normal_apply,point] using hz
  filter_upwards [ha] with s hs
  rintro ⟨t₀,h₀⟩
  let E := point m s ⁻¹' D
  have ho : IsOpen E := hD.preimage (by unfold point; fun_prop)
  have hall : EqOn (fun t ↦ t*U s+V s) (fun t ↦ t*U' s+V' s) E :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr hs) ho
      (by fun_prop) (by fun_prop)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho t₀ h₀
  have hh : t₀+r/2 ∈ ball t₀ r := by simp [mem_ball,abs_of_nonneg hr.le]; linarith
  have ha := hall (hr' hh)
  have hb := hall h₀
  change (t₀+r/2)*U s+V s = (t₀+r/2)*U' s+V' s at ha
  change t₀*U s+V s=t₀*U' s+V' s at hb
  have hu : U s = U' s := by
    apply (mul_left_cancel₀ (ne_of_gt hr) : r * U s = r * U' s → _)
    linarith only [ha,hb]
  exact ⟨hu,by simpa [hu] using hb⟩

def projectiveMap (c : Fin 8 → ℝ) (x : Plane) : Plane :=
  (c 0 + c 1*x.1 + c 2*x.2 + (c 6*x.1 + c 7*x.2)*x.1,
   c 3 + c 4*x.1 + c 5*x.2 + (c 6*x.1 + c 7*x.2)*x.2)


def projSlope (c : Fin 8 → ℝ) (m s : ℝ) : ℝ :=
  c 4-m*c 1+m*(c 5-m*c 2)+(c 6+c 7*m)*s

def projIntercept (c : Fin 8 → ℝ) (m s : ℝ) : ℝ :=
  c 3-m*c 0+(c 5-m*c 2)*s+c 7*s^2

lemma normal_projectiveMap (c : Fin 8 → ℝ) (m : ℝ) (x : Plane) :
    normal m (projectiveMap c x) = x.1*projSlope c m (normal m x)+projIntercept c m (normal m x) := by
  simp [projectiveMap, projSlope, projIntercept]; ring

theorem ae_projective_leaf_params (c : Fin 8 → ℝ) {U V : ℝ → ℝ} (hD : IsOpen D)
    (he : ∀ᵐ x : Plane ∂volume, x ∈ D → F x = projectiveMap c x)
    (hf : ∀ᵐ x : Plane ∂volume, x ∈ D → normal m (F x) = x.1 * U (normal m x) + V (normal m x)) :
    ∀ᵐ s : ℝ ∂volume, (∃ t, point m s t ∈ D) → U s = projSlope c m s ∧ V s = projIntercept c m s := by
  apply ae_leaf_params_unique hD
  filter_upwards [he,hf] with x hx hxp hxD
  rw [← hxp hxD, hx hxD, normal_projectiveMap]

end E101FourWebMollify
