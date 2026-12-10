import Submission.HNRadial.InvariantMean

/-! # A translation-invariant local integral on arbitrary bounded functions

`LocalIntegral.Λ` is a real linear functional on *actual functions*, not a.e. classes.
Its domain has no measurability condition: `HasCompactSupport` means only that the
closure of the nonzero set is compact. We extend Lebesgue integration positively
by M. Riesz extension and average translates with `EuclideanMean.avg`. In particular
Lebesgue integration is used only on its usual integrable domain.

For cancellation, see `tendsto_Λ_shiftOsc`, `cauchy_schwarz`, `sq_norm_Λℂ_le_compact`,
and `exists_pairing_one`. `Λℂ` is the complex-linear version.

Dependency: the supplied `InvariantMean.lean`. Compile it first and put the
directory containing `InvariantMean.olean` on `LEAN_PATH`.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open EuclideanMean (Bound)
namespace LocalIntegral

/-- Bounded functions whose (ordinary, not essential) support is relatively compact. -/
def space : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Bound f ∧ HasCompactSupport f}
  zero_mem' := ⟨⟨0, by simp⟩, .zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c _ hf => ⟨hf.1.mul c, hf.2.comp_left (g := fun y => c*y) (mul_zero c)⟩

abbrev LocalFun := ↥space
instance : FunLike LocalFun ℝ ℝ where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

@[ext] theorem ext {f g : LocalFun} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h
theorem bounded (f : LocalFun) : Bound f := f.property.1
theorem compactSupport (f : LocalFun) : HasCompactSupport f := f.property.2
@[simp] theorem add_apply (f g : LocalFun) (x : ℝ) : (f + g) x = f x + g x := rfl
@[simp] theorem sub_apply (f g : LocalFun) (x : ℝ) : (f - g) x = f x - g x := rfl
@[simp] theorem smul_apply (c : ℝ) (f : LocalFun) (x : ℝ) : (c • f) x = c * f x := rfl

/-- Convenience constructor for a bounded function vanishing outside `[a,b]`. -/
def ofInterval (f : ℝ → ℝ) (hf : Bound f) {a b : ℝ} (hs : Function.support f ⊆ Icc a b) :
    LocalFun := ⟨f, hf, .of_support_subset_isCompact isCompact_Icc hs⟩

/-- Embed a continuous compactly supported test function. -/
def ofContinuous (f : ℝ → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) : LocalFun :=
  ⟨f, by
    obtain ⟨B,hB⟩ := hf.abs.bddAbove_range_of_hasCompactSupport hs.abs
    exact ⟨⟨B, fun x => hB (mem_range_self x)⟩, hs⟩⟩

@[simp] theorem ofContinuous_apply (f : ℝ → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) (x : ℝ) :
    ofContinuous f hc hs x = f x := rfl

/-- `shift h f x = f (x + h)`. -/
def shift (h : ℝ) : LocalFun →ₗ[ℝ] LocalFun where
  toFun f := ⟨fun x => f (x+h), (bounded f).comp (· + h),
    (compactSupport f).comp_isClosedEmbedding (Homeomorph.addRight h).isClosedEmbedding⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (h : ℝ) (f : LocalFun) (x : ℝ) : shift h f x = f (x+h) := rfl
@[simp] theorem shift_shift (h k : ℝ) (f : LocalFun) : shift h (shift k f) = shift (h+k) f := by
  ext x; simp [add_assoc]

/-- A measurable majorant supported in `K`, equal to `B` on `K`. -/
def cutoff {K : Set ℝ} (hK : IsCompact K) (B : ℝ) : LocalFun := by
  classical
  refine ⟨K.indicator (fun _ => B), ⟨|B|, fun x => ?_⟩, .intro hK (fun x hx => indicator_of_notMem hx _)⟩
  by_cases hx : x ∈ K <;> simp [Set.indicator, hx, abs_nonneg]

@[simp] theorem cutoff_apply {K : Set ℝ} (hK : IsCompact K) (B x : ℝ) :
    cutoff hK B x = K.indicator (fun _ => B) x := rfl

theorem integrable_cutoff {K : Set ℝ} (hK : IsCompact K) (B : ℝ) : Integrable (cutoff hK B) :=
  (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)

private lemma cutoff_bounds {K : Set ℝ} (hK : IsCompact K) {f : LocalFun}
    (hs : Function.support f ⊆ K) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : ℝ) : |f x| ≤ cutoff hK B x := by
  by_cases hx : x ∈ K
  · simpa [hx] using hb x
  · simp [hx, Function.support_subset_iff'.mp hs x hx]

private lemma majorant (f : LocalFun) : ∃ g : LocalFun, Integrable g ∧ ∀ x, |f x| ≤ g x := by
  obtain ⟨B, hb⟩ := bounded f
  exact ⟨_, integrable_cutoff (compactSupport f).isCompact B,
    cutoff_bounds _ (subset_tsupport f) hb⟩

private def intSpace : Submodule ℝ LocalFun where
  carrier := {f : LocalFun | Integrable f volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

private def ordinary : LocalFun →ₗ.[ℝ] ℝ := ⟨intSpace, {
  toFun := fun f => ∫ x, f.val x
  map_add' := fun f g => integral_add' f.property g.property
  map_smul' := fun c f => integral_smul c (f.val : ℝ → ℝ) }⟩

private def cone : PointedCone ℝ LocalFun where
  carrier := {f | ∀ x, 0 ≤ f x}
  zero_mem' := fun _ => le_rfl
  add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
  smul_mem' := fun c _ hf x => mul_nonneg c.property (hf x)

private theorem exists_extension : ∃ L : LocalFun →ₗ[ℝ] ℝ,
    (∀ f : LocalFun, Integrable f → L f = ∫ x, f x) ∧
    (∀ f : LocalFun, (∀ x, 0 ≤ f x) → 0 ≤ L f) := by
  obtain ⟨L, hL, hpos⟩ := riesz_extension cone ordinary
    (fun _ h => integral_nonneg h) (fun f => by
      obtain ⟨g,hg,h⟩ := majorant f
      exact ⟨⟨g,hg⟩, fun x => by
        change 0 ≤ g x + f x
        linarith [(abs_le'.mp (h x)).2]⟩)
  exact ⟨L, fun f hf => hL ⟨f,hf⟩, hpos⟩

private def pre : LocalFun →ₗ[ℝ] ℝ := exists_extension.choose
private theorem pre_eq (f : LocalFun) (hf : Integrable f) : pre f = ∫ x, f x :=
  exists_extension.choose_spec.1 f hf
private theorem pre_nonneg (f : LocalFun) (hf : ∀ x, 0 ≤ f x) : 0 ≤ pre f :=
  exists_extension.choose_spec.2 f hf

private theorem abs_map_le_of_pos {L : LocalFun →ₗ[ℝ] ℝ}
    (hL : ∀ f : LocalFun, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    {f g : LocalFun} (h : ∀ x, |f x| ≤ g x) : |L f| ≤ L g := by
  have h₁ := hL (g - f) (fun x => sub_nonneg.2 (abs_le'.mp (h x)).1)
  have h₂ := hL (g + f) (fun x => by change 0 ≤ g x + f x; linarith [(abs_le'.mp (h x)).2])
  rw [map_sub] at h₁; rw [map_add] at h₂
  exact abs_le'.2 ⟨by linarith, by linarith⟩

private theorem orbit_bound (f : LocalFun) : Bound (fun h => pre (shift h f)) := by
  obtain ⟨g,hg,h⟩ := majorant f
  refine ⟨∫ x, g x, fun a => ?_⟩
  calc |pre (shift a f)| ≤ pre (shift a g) := abs_map_le_of_pos pre_nonneg (fun x => h (x+a))
       _ = ∫ x, g (x+a) := pre_eq _ (hg.comp_add_right a)
       _ = ∫ x, g x := integral_add_right_eq_self _ _

/-- Local integral, defined without assuming measurability of the input or its orbit. -/
def Λ : LocalFun →ₗ[ℝ] ℝ where
  toFun f := EuclideanMean.avg fun a => pre (shift a f)
  map_add' f g := by simp only [map_add]; exact EuclideanMean.avg_add (orbit_bound f) (orbit_bound g)
  map_smul' c f := by simp only [map_smul, RingHom.id_apply, smul_eq_mul]; exact EuclideanMean.avg_mul c (orbit_bound f)

theorem Λ_nonneg {f : LocalFun} (hf : ∀ x, 0 ≤ f x) : 0 ≤ Λ f :=
  EuclideanMean.avg_nonneg (orbit_bound f) (fun a => pre_nonneg _ (fun x => hf (x+a)))

@[simp] theorem Λ_shift (a : ℝ) (f : LocalFun) : Λ (shift a f) = Λ f := by
  change EuclideanMean.avg (fun h => pre (shift h (shift a f))) = _
  simp only [shift_shift]
  exact EuclideanMean.avg_shift a (orbit_bound f)

/-- Exact agreement with Lebesgue integration on all integrable members of the domain. -/
theorem Λ_eq_integral (f : LocalFun) (hf : Integrable f) : Λ f = ∫ x, f x := by
  have he (a : ℝ) : pre (shift a f) = ∫ x, f x :=
    (pre_eq _ (hf.comp_add_right a)).trans (integral_add_right_eq_self _ _)
  change EuclideanMean.avg (fun a => pre (shift a f)) = _
  simp only [he, EuclideanMean.avg_const]

theorem abs_Λ_le {f g : LocalFun} (h : ∀ x, |f x| ≤ g x) : |Λ f| ≤ Λ g :=
  abs_map_le_of_pos (fun _ => Λ_nonneg) h

/-- Sharp sup bound on each fixed compact support, with no measurability assumption. -/
theorem abs_Λ_le_compact {K : Set ℝ} (hK : IsCompact K) {f : LocalFun}
    (hs : Function.support f ⊆ K) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |Λ f| ≤ volume.real K * B := by
  calc |Λ f| ≤ Λ (cutoff hK B) := abs_Λ_le (cutoff_bounds hK hs hb)
       _ = ∫ x, K.indicator (fun _ => B) x := Λ_eq_integral _ (integrable_cutoff _ _)
       _ = volume.real K * B := integral_indicator_const _ hK.measurableSet

theorem abs_Λ_le_interval {f : LocalFun} {a b B : ℝ} (hab : a ≤ b)
    (hs : Function.support f ⊆ Icc a b) (hb : ∀ x, |f x| ≤ B) : |Λ f| ≤ (b-a)*B := by
  simpa [Real.volume_real_Icc_of_le hab] using abs_Λ_le_compact isCompact_Icc hs hb


/-- On this domain a.e. strong measurability already implies integrability. -/
theorem Λ_eq_integral_of_aestronglyMeasurable (f : LocalFun) (hf : AEStronglyMeasurable f volume) :
    Λ f = ∫ x, f x := by
  obtain ⟨g, hg, h⟩ := majorant f
  exact Λ_eq_integral _ (hg.mono' hf (.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x)))

theorem Λ_eq_integral_of_continuous (f : LocalFun) (hf : Continuous f) : Λ f = ∫ x, f x :=
  Λ_eq_integral _ (hf.integrable_of_hasCompactSupport (compactSupport f))

@[simp] theorem Λ_ofContinuous (f : ℝ → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) :
    Λ (ofContinuous f hc hs) = ∫ x, f x := Λ_eq_integral_of_continuous _ hc

/-- Nonnegative continuous tests positive somewhere have strictly positive local integral. -/
theorem Λ_pos {f : LocalFun} (hc : Continuous f) (h₀ : ∀ t, 0 ≤ f t) {x : ℝ} (hx : 0 < f x) :
    0 < Λ f := by
  rw [Λ_eq_integral_of_continuous f hc]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (compactSupport f) h₀ hx.ne'

theorem Λ_mono {f g : LocalFun} (h : ∀ x, f x ≤ g x) : Λ f ≤ Λ g := by
  have H := Λ_nonneg (f := g-f) (fun x => sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at H

/-- Multiply a local test by any bounded function, with no support condition on the latter. -/
def weight (f : LocalFun) (g : ℝ → ℝ) (hg : Bound g) : LocalFun := by
  refine ⟨fun x => f x * g x, ?_, (compactSupport f).mul_right⟩
  obtain ⟨A, hA⟩ := bounded f
  obtain ⟨B, hB⟩ := hg
  exact ⟨A*B, fun x => (abs_mul ..).trans_le
    (mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA 0)))⟩

/-- Pointwise product of two local functions. -/
def product (f g : LocalFun) : LocalFun := weight f g (bounded g)

@[simp] theorem product_apply (f g : LocalFun) (x : ℝ) : product f g x = f x * g x := rfl

/-- Cauchy–Schwarz for the real local integral, including null vectors. -/
theorem cauchy_schwarz (f g : LocalFun) :
    Λ (product f g) ^ 2 ≤ Λ (product f f) * Λ (product g g) := by
  have H (u : ℝ) : 0 ≤ Λ (product f f) * (u*u) + (2*Λ (product f g))*u + Λ (product g g) := by
    let v := u • f + g
    have hv : product v v = (u*u) • product f f + (2*u) • product f g + product g g := by
      ext x; simp [v]; ring
    have h := Λ_nonneg (f := product v v) fun x => mul_self_nonneg (v x)
    rw [hv] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    linarith only [h]
  have hd := discrim_le_zero H
  unfold discrim at hd
  linarith only [hd]

/-- The fixed-support Cauchy–Schwarz bound needed when averaging finite sums in Step 3. -/
theorem sq_Λ_le_compact {K : Set ℝ} (hK : IsCompact K) {f : LocalFun}
    (hs : Function.support f ⊆ K) : Λ f ^ 2 ≤ volume.real K * Λ (product f f) := by
  let e := cutoff hK 1
  have ef : product e f = f := by
    ext x; by_cases hx : x ∈ K <;> simp [e, hx, Function.support_subset_iff'.mp hs]
  have ee : product e e = e := by ext x; by_cases hx : x ∈ K <;> simp [e, hx]
  have he : Λ e = volume.real K := by
    rw [Λ_eq_integral e (integrable_cutoff hK 1)]; simp [e, hK.measurableSet]
  simpa only [ef, ee, he] using cauchy_schwarz e f

/-- Uniform convergence to zero on a fixed compact support implies convergence of `Λ`,
even for a net of nonmeasurable functions. -/
theorem tendsto_Λ_zero {ι : Type*} {l : Filter ι} {u : ι → LocalFun} {K : Set ℝ}
    (hK : IsCompact K) (hs : ∀ᶠ i in l, Function.support (u i) ⊆ K)
    (hu : ∀ ε > 0, ∀ᶠ i in l, ∀ x, |u i x| ≤ ε) : Tendsto (fun i => Λ (u i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < volume.real K + 1 := by positivity
  have hη := div_pos hε hp
  filter_upwards [hs, hu _ hη] with i hi hb
  rw [Real.dist_eq, sub_zero]
  calc |Λ (u i)| ≤ volume.real K * (ε / (volume.real K + 1)) := abs_Λ_le_compact hK hi hb
       _ < (volume.real K + 1) * (ε / (volume.real K + 1)) := by gcongr; linarith
       _ = ε := by field_simp

/-- The common support for `f` and **all** shifts by `|h| ≤ 1`. -/
theorem exists_common_support {E : Type*} [Zero E] {f : ℝ → E} (hf : HasCompactSupport f) :
    ∃ K : Set ℝ, IsCompact K ∧ Function.support f ⊆ K ∧
      ∀ h : ℝ, |h| ≤ 1 → Function.support (fun t => f (t+h)) ⊆ K := by
  obtain ⟨a, ha⟩ := hf.isCompact.bddBelow
  obtain ⟨b, hb⟩ := hf.isCompact.bddAbove
  have hmem {x} (hx : f x ≠ 0) : a ≤ x ∧ x ≤ b :=
    ⟨ha (subset_tsupport f hx), hb (subset_tsupport f hx)⟩
  refine ⟨Icc (a-1) (b+1), isCompact_Icc, fun x hx => ?_, fun h hh x hx => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hmem hx
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h₁,h₂⟩ := hmem (x := x+h) hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hh
    exact ⟨by linarith, by linarith⟩

/-- Translates of a uniformly continuous function converge in the uniform topology. -/
theorem tendstoUniformly_shift {E : Type*} [PseudoMetricSpace E] {f : ℝ → E} (hf : UniformContinuous f) :
    TendstoUniformly (fun h x => f (x+h)) f (𝓝 (0:ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh x
  rw [dist_comm]
  exact hd (by simpa [Metric.mem_ball, Real.dist_eq] using hh : dist (x+h) x < δ)

/-- The integrand in the translation-continuity estimate, for real, complex, or vector tests. -/
def shiftOsc {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → E) (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (h : ℝ) : LocalFun :=
  ofContinuous (fun x => ‖ψ (x+h) - ψ x‖) ((hc.comp (continuous_id.add_const h)).sub hc).norm
    (((hs.comp_isClosedEmbedding (Homeomorph.addRight h).isClosedEmbedding).sub hs).norm)

@[simp] theorem shiftOsc_apply {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → E) (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (h x : ℝ) : shiftOsc ψ hc hs h x = ‖ψ (x+h) - ψ x‖ := rfl

/-- `Λₜ ‖ψ(t+h)−ψ(t)‖ → 0` for compactly supported continuous tests. -/
theorem tendsto_Λ_shiftOsc {E : Type*} [NormedAddCommGroup E] (ψ : ℝ → E) (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) : Tendsto (fun h => Λ (shiftOsc ψ hc hs h)) (𝓝 0) (𝓝 0) := by
  obtain ⟨K, hK, hψ, hshift⟩ := exists_common_support hs
  apply tendsto_Λ_zero hK
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    have hh' : |h| ≤ 1 := (show |h| < 1 by simpa [Metric.mem_ball, Real.dist_eq] using hh).le
    apply Function.support_subset_iff'.2
    intro x hx
    simp [Function.support_subset_iff'.mp hψ x hx, Function.support_subset_iff'.mp (hshift h hh') x hx]
  · intro ε hε
    have hu := tendstoUniformly_shift (hs.uniformContinuous_of_continuous hc)
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with h hh x
    simpa [dist_eq_norm] using ((dist_comm _ _).trans_lt (hh x)).le

/- ## Pairing and normalized test weights -/

/-- Correlation with a translated first factor. -/
def pairing (p q : LocalFun) (s : ℝ) : ℝ := Λ (product (shift s p) q)

/-- Even for a nonmeasurable second factor the correlation varies continuously when `p`
is continuous. In fact the modulus of continuity is uniform in the base point. -/
theorem pairing_uniformContinuous (p q : LocalFun) (hp : Continuous p) : UniformContinuous (pairing p q) := by
  obtain ⟨B, hB⟩ := bounded q
  let K := tsupport q
  have hK : IsCompact K := compactSupport q
  have B₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have C₀ : 0 ≤ volume.real K * B := mul_nonneg (by positivity) B₀
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let η := ε / (volume.real K * B + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp ((compactSupport p).uniformContinuous_of_continuous hp) η hη
  refine ⟨δ, hδ, fun {a b} hab => ?_⟩
  let u := product (shift a p) q - product (shift b p) q
  have hs : Function.support u ⊆ K := Function.support_subset_iff'.mpr (fun x hx => by
    have hq := Function.support_subset_iff'.mp (subset_tsupport q) x hx
    simp [u,hq])
  have hu (x : ℝ) : |u x| ≤ η * B := by
    have hd' : |p (x+a) - p (x+b)| ≤ η := by
      rw [← Real.dist_eq]; exact (hd (by simpa using hab : dist (x+a) (x+b) < δ)).le
    simpa [u, ← sub_mul, abs_mul] using (mul_le_mul hd' (hB x) (abs_nonneg _) hη.le)
  change dist (Λ (product (shift a p) q)) (Λ (product (shift b p) q)) < ε
  rw [Real.dist_eq, ← map_sub]
  calc |Λ u| ≤ volume.real K * (η * B) := abs_Λ_le_compact hK hs hu
       _ = (volume.real K * B) * η := by ring
       _ < (volume.real K * B + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
       _ = ε := by dsimp [η]; field_simp [show volume.real K * B + 1 ≠ 0 by linarith]

/-- A normalized second factor turns the correlation into the constant `1` on `J`
when the first factor is `1` throughout the required overlap. -/
theorem pairing_eq_one_on {p q : LocalFun} {J : Set ℝ} (hq : Λ q = 1)
    (hp : ∀ s ∈ J, ∀ t ∈ Function.support q, p (t+s) = 1) : EqOn (pairing p q) 1 J := by
  intro s hs
  have he : product (shift s p) q = q := by
    ext t
    by_cases ht : t ∈ Function.support q
    · simp [hp s hs t ht]
    · have hz : q t = 0 := not_ne_iff.mp ht
      simp [hz]
  exact (congrArg Λ he).trans hq

open scoped Pointwise

/-- There is a nonnegative continuous test of local integral `1` inside every nonempty open set. -/
theorem exists_normalized_test {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q : LocalFun, Continuous q ∧ (∀ x, 0 ≤ q x) ∧ tsupport q ⊆ U ∧ Λ q = 1 := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨g,h1,hg,hs,hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := a)) hU (singleton_subset_iff.mpr ha)
  let v := ofContinuous g g.continuous hg
  have hv : 0 < Λ v := Λ_pos (f := v) g.continuous (fun x => (hg01 x).1) (x := a) (by
    change 0 < g a; rw [h1 (mem_singleton a)]; exact zero_lt_one)
  refine ⟨(Λ v)⁻¹ • v, continuous_const.mul g.continuous,
    fun x => mul_nonneg (inv_nonneg.mpr hv.le) (hg01 x).1, ?_, ?_⟩
  · exact (closure_mono (Function.support_const_smul_subset (Λ v)⁻¹ (v : ℝ → ℝ))).trans hs
  · simp [hv.ne']

/-- Step 4 cutoff witnesses: `p` is supported strictly above zero, `q` strictly below,
and their translated pairing is `1` on any prescribed compact `J ⊂ (0,∞)`. -/
theorem exists_pairing_one {J : Set ℝ} (hJ : IsCompact J) (hpos : J ⊆ Ioi 0) :
    ∃ p q : LocalFun, Continuous p ∧ Continuous q ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      tsupport p ⊆ Ioi 0 ∧ tsupport q ⊆ Iio 0 ∧ Λ q = 1 ∧ EqOn (pairing p q) 1 J := by
  obtain ⟨a,ha,hm⟩ := (hJ.insert (1 : ℝ)).exists_isLeast (insert_nonempty _ _)
  have ha₀ : 0 < a := (insert_subset (by norm_num : (1:ℝ) ∈ Ioi 0) hpos) ha
  have hne : (Ioo (-a) (0 : ℝ)).Nonempty := nonempty_Ioo.mpr (neg_lt_zero.mpr ha₀)
  obtain ⟨q,hqc,hq₀,hqs,hq₁⟩ := exists_normalized_test isOpen_Ioo hne
  have inc : J + tsupport q ⊆ Ioi (0:ℝ) := by
    rintro _ ⟨s,hs,t,ht,rfl⟩
    have hst : a ≤ s := hm (mem_insert_of_mem _ hs)
    have htt := (hqs ht).1
    change 0 < s+t; linarith
  obtain ⟨p,h1,hp,hps,hp01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (hJ.add (compactSupport q).isCompact) isOpen_Ioi inc
  refine ⟨ofContinuous p p.continuous hp,q,p.continuous,hqc,fun x => (hp01 x).1,hq₀,hps,
    fun t ht => (hqs ht).2, hq₁,pairing_eq_one_on hq₁ ?_⟩
  intro s hs t ht
  have := h1 (Set.add_mem_add hs (subset_tsupport q ht))
  change p (t+s) = 1
  simpa [add_comm] using this

/- ## Complexification -/

/-- The complex domain, again with no measurability or a.e. quotient. -/
def complexSpace : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) ∧ HasCompactSupport f}
  zero_mem' := ⟨⟨0, by simp⟩, .zero⟩
  add_mem' := by
    rintro f g ⟨⟨A,hA⟩,hf⟩ ⟨⟨B,hB⟩,hg⟩
    exact ⟨⟨A+B, fun x => (norm_add_le ..).trans (add_le_add (hA x) (hB x))⟩, hf.add hg⟩
  smul_mem' := by
    rintro c f ⟨⟨A,hA⟩,hf⟩
    exact ⟨⟨‖c‖*A, fun x => (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (hA x) (norm_nonneg c))⟩,
      hf.comp_left (g := fun y => c*y) (mul_zero c)⟩

abbrev CLocalFun := ↥complexSpace
instance : FunLike CLocalFun ℝ ℂ where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext h

/-- Constructor for compactly supported continuous complex tests. -/
def cofContinuous (f : ℝ → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) : CLocalFun :=
  ⟨f, by
    obtain ⟨B,hB⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hs.norm
    exact ⟨⟨B, fun x => hB (mem_range_self x)⟩, hs⟩⟩

private def part (p : ℂ → ℝ) (hp₀ : p 0 = 0) (hp : ∀ z, |p z| ≤ ‖z‖) (f : CLocalFun) : LocalFun :=
  ⟨fun x => p (f x), by
    obtain ⟨B,hB⟩ := f.property.1
    exact ⟨⟨B,fun x => (hp _).trans (hB x)⟩, f.property.2.comp_left hp₀⟩⟩

def realPart : CLocalFun → LocalFun := part Complex.re rfl Complex.abs_re_le_norm
def imagPart : CLocalFun → LocalFun := part Complex.im rfl Complex.abs_im_le_norm
def normPart : CLocalFun → LocalFun := part norm norm_zero fun z => (abs_of_nonneg (norm_nonneg z)).le

/-- Complex-linear extension, with real and imaginary parts computed separately. -/
def Λℂ : CLocalFun →ₗ[ℂ] ℂ where
  toFun f := ⟨Λ (realPart f), Λ (imagPart f)⟩
  map_add' f g := by
    have hr : realPart (f+g) = realPart f + realPart g := rfl
    have hi : imagPart (f+g) = imagPart f + imagPart g := rfl
    exact Complex.ext (by simp [hr]) (by simp [hi])
  map_smul' c f := by
    have hr : realPart (c • f) = c.re • realPart f - c.im • imagPart f := rfl
    have hi : imagPart (c • f) = c.re • imagPart f + c.im • realPart f := rfl
    apply Complex.ext
    · simp [hr, Complex.mul_re, smul_eq_mul]
    · simp [hi, Complex.mul_im, smul_eq_mul]

@[simp] theorem Λℂ_re (f : CLocalFun) : (Λℂ f).re = Λ (realPart f) := rfl
@[simp] theorem Λℂ_im (f : CLocalFun) : (Λℂ f).im = Λ (imagPart f) := rfl

def cshift (h : ℝ) : CLocalFun →ₗ[ℂ] CLocalFun where
  toFun f := ⟨fun x => f (x+h), by
    obtain ⟨B,hB⟩ := f.property.1
    exact ⟨⟨B,fun x => hB (x+h)⟩, f.property.2.comp_isClosedEmbedding (Homeomorph.addRight h).isClosedEmbedding⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Λℂ_shift (h : ℝ) (f : CLocalFun) : Λℂ (cshift h f) = Λℂ f :=
  Complex.ext (Λ_shift h (realPart f)) (Λ_shift h (imagPart f))

theorem Λℂ_eq_integral (f : CLocalFun) (hf : Integrable f) : Λℂ f = ∫ x, f x :=
  Complex.ext ((Λ_eq_integral _ hf.re).trans (integral_re hf))
    ((Λ_eq_integral _ hf.im).trans (integral_im hf))

@[simp] theorem Λℂ_ofContinuous (f : ℝ → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    Λℂ (cofContinuous f hc hs) = ∫ x, f x :=
  Λℂ_eq_integral _ (hc.integrable_of_hasCompactSupport hs)

/-- Complex analogue of the usual integral triangle inequality, also for nonmeasurable inputs. -/
theorem norm_Λℂ_le (f : CLocalFun) : ‖Λℂ f‖ ≤ Λ (normPart f) := by
  by_cases hz : Λℂ f = 0
  · simpa [hz] using (Λ_nonneg (f := normPart f) (fun x => norm_nonneg (f x)))
  let c : ℂ := (‖Λℂ f‖ : ℂ) / Λℂ f
  have hc : ‖c‖ = 1 := by simp [c, hz]
  have hr : Λℂ (c • f) = (‖Λℂ f‖ : ℂ) := by simp [c, smul_eq_mul, div_mul_cancel₀ _ hz]
  calc ‖Λℂ f‖ = (Λℂ (c • f)).re := by rw [hr, Complex.ofReal_re]
       _ = Λ (realPart (c • f)) := rfl
       _ ≤ Λ (normPart f) := Λ_mono fun x => by
         change (c*f x).re ≤ ‖f x‖
         simpa [hc] using Complex.re_le_norm (c*f x)

theorem support_normPart (f : CLocalFun) : Function.support (normPart f) = Function.support f := by
  ext x; change ‖f x‖ ≠ 0 ↔ f x ≠ 0; exact norm_ne_zero_iff

theorem norm_Λℂ_le_compact {K : Set ℝ} (hK : IsCompact K) {f : CLocalFun}
    (hs : Function.support f ⊆ K) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) : ‖Λℂ f‖ ≤ volume.real K * B := by
  have h : Function.support (normPart f) ⊆ K := (support_normPart f).subset.trans hs
  exact (norm_Λℂ_le f).trans ((le_abs_self _).trans
    (abs_Λ_le_compact hK h (fun x => (abs_of_nonneg (norm_nonneg (f x))).trans_le (hb x))))

/-- `‖Λℂ f‖² ≤ |K| Λ(‖f‖²)` for an arbitrary field supported on `K`. -/
theorem sq_norm_Λℂ_le_compact {K : Set ℝ} (hK : IsCompact K) {f : CLocalFun}
    (hs : Function.support f ⊆ K) : ‖Λℂ f‖ ^ 2 ≤ volume.real K * Λ (product (normPart f) (normPart f)) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_Λℂ_le f) 2).trans
    (sq_Λ_le_compact hK (by rwa [support_normPart]))

/-- Embedding of real local functions in complex ones. -/
def complexify (f : LocalFun) : CLocalFun := ⟨fun x => (f x : ℂ), by
  obtain ⟨B,hB⟩ := bounded f
  exact ⟨⟨B, fun x => by simpa using hB x⟩, (compactSupport f).comp_left Complex.ofReal_zero⟩⟩

@[simp] theorem Λℂ_complexify (f : LocalFun) : Λℂ (complexify f) = (Λ f : ℂ) := by
  exact Complex.ext rfl (show Λ (0 : LocalFun) = 0 from map_zero _)

/-- Multiply a (possibly nonmeasurable) globally bounded complex coefficient by a local weight.
There is no support condition on the coefficient. -/
def cweight (p : CLocalFun) (F : ℝ → ℂ) (hF : ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B) : CLocalFun :=
  ⟨fun x => p x * F x, by
    obtain ⟨A,hA⟩ := p.property.1
    obtain ⟨B,hB⟩ := hF
    exact ⟨⟨A*B,fun x => (norm_mul ..).trans_le
      (mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA 0)))⟩, p.property.2.mul_right⟩⟩

end LocalIntegral
