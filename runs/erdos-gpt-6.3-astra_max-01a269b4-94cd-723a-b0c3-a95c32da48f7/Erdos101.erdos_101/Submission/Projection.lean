import Submission.Tangent
import Submission.Additive

/-!
# Faithful projections and field derivations

The incidence equations have a strict derivative with kernel the tangent motions.
The projection parametrization spans this kernel, so a local inverse theorem realizes
nearby solutions by projections. Finite approximability now gives a faithful projection
of the lift. Differentiating the incidence relations over the rationals also gives an
infinitesimal projective equation, invariant under changes of coordinates.
-/

/-
# Detecting algebraicity by derivations

On a transcendence basis of `ℝ` over `ℚ`, prescribe the dual-number values `t + ε`.
Formal smoothness lifts this prescription to all of `ℝ`, and taking the coefficient
of `ε` gives a derivation sending every member of the basis to `1`.
-/

namespace Four

open TrivSqZeroExt

/-- Extend a dual-number lift of the structure map across a formally smooth extension,
then take the second coordinate. -/
private theorem deriv_of_smooth {A : Type} [CommRing A] [Algebra A ℝ]
    [Algebra.FormallySmooth A ℝ] (g : A →+* DualNumber ℝ)
    (hg : ∀ a, fst (g a) = algebraMap A ℝ a) :
    ∃ D : Derivation ℚ ℝ ℝ, ∀ a : A, D (algebraMap A ℝ a) = snd (g a) := by
  let := g.toAlgebra
  let π : DualNumber ℝ →ₐ[A] ℝ := { fstHom ℝ ℝ ℝ with commutes' := hg }
  have surj : Function.Surjective π := fst_surjective
  have nil : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℝ ℝ⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℝ) π surj nil
  have hf (t : ℝ) : fst (f t) = t :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℝ) π surj nil t
  let d : ℝ →ₗ[ℚ] ℝ :=
    ((sndHom ℝ ℝ).toAddMonoidHom.comp f.toRingHom.toAddMonoidHom).toRatLinearMap
  refine ⟨Derivation.mk' d ?_, ?_⟩
  · intro x y
    change snd (f (x * y)) = x • snd (f y) + y • snd (f x)
    rw [map_mul, DualNumber.snd_mul, hf, hf, smul_eq_mul, smul_eq_mul, mul_comm _ y]
  · intro a
    exact congrArg snd (f.commutes a)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Passing to the fraction field of the polynomial algebra is a localization,
and the remaining field extension is algebraic and separable. -/
private theorem smooth_of_basis {ι : Type} {v : ι → ℝ} (hb : IsTranscendenceBasis ℚ v) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v)) ℝ := by
  have := hb.isAlgebraic_field
  have : Algebra.FormallyEtale (IntermediateField.adjoin ℚ (Set.range v)) ℝ :=
    Algebra.FormallyEtale.of_isSeparable _ ℝ
  have : Algebra.FormallySmooth (Algebra.adjoin ℚ (Set.range v))
      (IntermediateField.adjoin ℚ (Set.range v)) :=
    .of_isLocalization (nonZeroDivisors _)
  exact .comp _ (IntermediateField.adjoin ℚ (Set.range v)) _

open MvPolynomial in
private theorem deriv_on_basis {ι : Type} {v : ι → ℝ} (hb : IsTranscendenceBasis ℚ v) :
    ∃ D : Derivation ℚ ℝ ℝ, ∀ i, D (v i) = 1 := by
  have := smooth_of_basis hb
  let w : ι → DualNumber ℝ := fun i => (v i, 1)
  let g := (aeval (R := ℚ) w).comp hb.1.repr
  obtain ⟨D, hD⟩ := deriv_of_smooth g.toRingHom (by
    intro a
    change (fstHom ℚ ℝ ℝ) (aeval w (hb.1.repr a)) = (a : ℝ)
    rw [comp_aeval_apply]
    exact hb.1.aeval_repr a)
  refine ⟨D, fun i => ?_⟩
  specialize hD (hb.1.aevalEquiv (X i))
  rw [hb.1.algebraMap_aevalEquiv, aeval_X] at hD
  refine hD.trans ?_
  change snd (aeval w (hb.1.aevalEquiv.symm (hb.1.aevalEquiv (X i)))) = 1
  rw [AlgEquiv.symm_apply_apply, aeval_X]
  rfl

/-- A real killed by every `ℚ`-derivation of `ℝ` is algebraic over `ℚ`. -/
theorem alg_of_deriv (x : ℝ) (h : ∀ D : Derivation ℚ ℝ ℝ, D x = 0) : IsAlgebraic ℚ x := by
  by_contra hx
  have hi : AlgebraicIndepOn ℚ id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set ℝ))).mpr hx
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨D, hD⟩ := deriv_on_basis hb
  exact one_ne_zero ((hD ⟨x, hs rfl⟩).symm.trans (h D))

end Four

/- # Local parametrization of a zero set by a map spanning the kernel -/

namespace Four

open Filter Topology

variable {E P F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Postcompose with a left inverse of the derivative to apply the inverse function theorem. -/
private theorem local_inj_of_injective_strict_deriv {g : E → F} {A : E →L[ℝ] F} {a : E}
    (hg : HasStrictFDerivAt g A a) (hi : Function.Injective A) :
    ∃ t ∈ 𝓝 a, Set.InjOn g t := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨B, hB⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hid : B.comp A = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) :=
    ContinuousLinearMap.ext hB
  have h := B.hasStrictFDerivAt.comp a hg
  rw [hid] at h
  let e := h.toOpenPartialHomeomorph _
  refine ⟨e.source, e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, ?_⟩
  exact fun _ hu _ hv huv => e.injOn hu hv (congrArg B huv)

/-- If `p` parametrizes zeros of `f` and its derivative covers the kernel of the
strict derivative of `f`, then `p` locally covers every zero of `f`. -/
theorem local_surj_zero {L : E →L[ℝ] F} {M : P →L[ℝ] E} (f : E → F) (p : P → E) (x : P)
    (hf : HasStrictFDerivAt f L (p x)) (hp : HasStrictFDerivAt p M x)
    (hfp : ∀ᶠ y in 𝓝 x, f (p y) = 0)
    (hker : LinearMap.ker L.toLinearMap ≤ LinearMap.range M.toLinearMap)
    {s : Set P} (hs : s ∈ 𝓝 x) : ∀ᶠ z in 𝓝 (p x), f z = 0 → z ∈ p '' s := by
  let K := LinearMap.ker L.toLinearMap
  obtain ⟨r, hr⟩ : K.subtypeL.HasLeftInverse :=
    .of_injective_of_finiteDimensional Subtype.val_injective
  -- The projection onto K distinguishes nearby points on the same level set of f.
  have hi : Function.Injective (L.prod r) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let w : K := ⟨z, congrArg Prod.fst hz⟩
    have hw : w = 0 := (hr w).symm.trans (congrArg Prod.snd hz)
    exact congrArg Subtype.val hw
  obtain ⟨t, ht, hit⟩ := local_inj_of_injective_strict_deriv (hf.prodMk r.hasStrictFDerivAt) hi
  -- All nearby projection values are attained by p, even after shrinking the parameter set.
  have hsurj : (r.comp M).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨y, hy⟩ := hker w.property
    exact ⟨y, (congrArg r hy).trans (hr w)⟩
  let := FiniteDimensional.complete ℝ P
  let := FiniteDimensional.complete ℝ K
  have hopen := (r.hasStrictFDerivAt.comp x hp).map_nhds_eq_of_surj hsurj
  let u := {y | y ∈ s ∧ p y ∈ t ∧ f (p y) = 0}
  have hu : u ∈ 𝓝 x := inter_mem hs (inter_mem (hp.continuousAt.preimage_mem_nhds ht) hfp)
  have hu' : (fun y => r (p y)) '' u ∈ 𝓝 (r (p x)) := by
    rw [← hopen]
    exact image_mem_map hu
  filter_upwards [ht, r.continuous.continuousAt.preimage_mem_nhds hu'] with z hzt hz
  intro hfz
  obtain ⟨y, ⟨hys, hypt, hfy⟩, hy⟩ := hz
  exact ⟨y, hys, hit hypt hzt (Prod.ext (hfy.trans hfz.symm) hy)⟩

end Four

/- Finite realizability of the lifted incidence structure via the derivative test. -/
namespace Four
noncomputable section
open Filter Topology

def shadow {ι : Type} [Fintype ι] (a b c v : Vec ι) : P :=
  ((a ⬝ᵥ v) / (c ⬝ᵥ v),(b ⬝ᵥ v) / (c ⬝ᵥ v))

/-- A linear projective image with distinct first coordinates and no five collinear. -/
def Faithful {ι J : Type} [Fintype J] (v : ι → Vec J) : Prop :=
  ∃ a b c : Vec J, (∀ i, c ⬝ᵥ v i ≠ 0) ∧ Function.Injective (fun i => (shadow a b c (v i)).1) ∧
    ∀ h : Fin 5 → ι, Function.Injective h → ¬ ∃ p, ∀ i, Hits (shadow a b c (v (h i))) p

def FaithfulLemma := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} (N : Net ι κ d),
  N.Rigid → N.Realizable → Faithful N.col

def TangentField {ι J : Type} [Fintype J] (v : ι → Vec J) :=
  ∀ D : Derivation ℚ ℝ ℝ, ∃ (M : J → Vec J) (q : ι → ℝ),
    ∀ i j, D (v i j) = M j ⬝ᵥ v i + q i * v i j

def FieldLemma := ∀ {ι κ : Type} {d : ℕ} (N : Net ι κ d), N.Rigid → TangentField N.col
end
end Four

/- Infinitesimal projectivity of all the coordinates of a rigid net. -/
namespace Four
noncomputable section

variable {ι κ : Type} {d : ℕ}

/-- Differentiating the incidences gives a tangent motion, so its velocity
component has the form prescribed by rigidity. -/
private lemma velocity_deriv (N : Net ι κ d) (hr : N.Rigid) (D : Derivation ℚ ℝ ℝ) :
    ∃ a h : Vec (Ext d), ∀ i,
      D (N.W i).1.v = a ⬝ᵥ N.col i + (N.W i).1.v * (h ⬝ᵥ N.col i) := by
  have ht : N.Tangent (fun i => (D (N.W i).1.v, D (N.W i).2)) := by
    intro e
    obtain ⟨x, hx⟩ := N.along e
    refine ⟨D x, -D (N.t e), fun k => ?_⟩
    rw [← hx k, map_add, D.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨a, _, h, _, hU⟩ := hr.2 _ ht
  exact ⟨a, h, fun i => congrArg Prod.fst (hU i)⟩

/-- On a rigid net every edgewise affine scalar function is a linear form
on the lifted columns: apply rigidity to the motion with zero velocity. -/
private lemma linear_of_flat (N : Net ι κ d) (hr : N.Rigid) (f : ι → ℝ)
    (hf : ∀ e, Flat (fun k => (N.W (N.e e k)).1.v) (fun k => f (N.e e k))) :
    ∃ b : Vec (Ext d), ∀ i, f i = b ⬝ᵥ N.col i := by
  have ht : N.Tangent (fun i => (0, f i)) := by
    intro e
    simpa only [mul_zero, add_zero] using hf e
  obtain ⟨a, b, h, hu, hU⟩ := hr.2 _ ht
  obtain ⟨_, rfl⟩ := hr.1 a h hu fun i => (congrArg Prod.fst (hU i)).symm
  refine ⟨b, fun i => ?_⟩
  simpa only [basic, zero_dotProduct, mul_zero, add_zero] using congrArg Prod.snd (hU i)

/-- For a column `u + v • w` along an edge, the quadratic terms cancel
when we subtract the common projective correction from the derivative. -/
private lemma corrected_deriv_flat (N : Net ι κ d) (D : Derivation ℚ ℝ ℝ)
    (a h : Vec (Ext d))
    (hv : ∀ i, D (N.W i).1.v = a ⬝ᵥ N.col i + (N.W i).1.v * (h ⬝ᵥ N.col i))
    (j : Ext d) (e : κ) :
    Flat (fun k => (N.W (N.e e k)).1.v)
      (fun k => D (N.col (N.e e k) j) - (h ⬝ᵥ N.col (N.e e k)) * N.col (N.e e k) j) := by
  have he := N.flat e
  unfold Flat at he
  choose u w huw using he
  have hcol (k : Slot) : N.col (N.e e k) = u + (N.W (N.e e k)).1.v • w :=
    funext fun l => huw l k
  refine ⟨D (u j) + (a ⬝ᵥ u) * w j - (h ⬝ᵥ u) * u j,
    D (w j) + (a ⬝ᵥ w) * w j - (h ⬝ᵥ w) * u j, fun k => ?_⟩
  simp only [hcol k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    D.leibniz, hv, dotProduct_add, dotProduct_smul]
  ring

theorem fieldLemma : FieldLemma := by
  intro ι κ d N hr D
  obtain ⟨a, h, hv⟩ := velocity_deriv N hr D
  choose M hM using fun j => linear_of_flat N hr
    (fun i => D (N.col i j) - (h ⬝ᵥ N.col i) * N.col i j)
    (corrected_deriv_flat N D a h hv j)
  exact ⟨M, fun i => h ⬝ᵥ N.col i, fun i j => sub_eq_iff_eq_add.mp (hM j i)⟩

end
end Four

/- The finite projection equations. -/
namespace Four
noncomputable section
open Filter Topology

namespace Scene
theorem rigidity : RigidLemma := rigidLemma rankLemma kernelLemma completeLemma (by
  intro n L d D χ ht
  exact ⟨motionGauge n L D χ ht, motionGauge_apply n L D χ ht⟩)
end Scene

abbrev Change (d : ℕ) := Vec (Ext d) × Vec (Ext d) × Vec (Ext d)

namespace Net
variable {ι κ : Type} {d : ℕ} (N : Net ι κ d)

def assess (p : ι → P) (i : κ) :=
  flaw (fun k => (p (N.e i k)).1) (fun k => (p (N.e i k)).2)

def denom (c : Change d) : Vec (Ext d) := Pi.single (unitIx d) 1 - c.2.2

def project (c : Change d) (i : ι) :=
  shadow (Pi.single (velIx d) 1 + c.1) (Pi.single none 1 + c.2.1) (denom c) (N.col i)

@[simp] lemma denom_dot (c : Change d) (i : ι) :
    denom c ⬝ᵥ N.col i = 1 - c.2.2 ⬝ᵥ N.col i := by
  rw [denom, sub_dotProduct, single_dotProduct, one_mul]; rfl
lemma project_eq (c : Change d) (i : ι) : N.project c i =
    (((N.point i).1 + c.1 ⬝ᵥ N.col i)/(1-c.2.2 ⬝ᵥ N.col i),
     ((N.point i).2 + c.2.1 ⬝ᵥ N.col i)/(1-c.2.2 ⬝ᵥ N.col i)) := by
  rw [project, shadow, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, denom_dot]; rfl
@[simp] lemma project_zero : N.project 0 = N.point := by
  funext i; rw [project_eq]; simp
end Net

def AssessLemma := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} (N : Net ι κ d),
   ∃ D : (ι → P) →L[ℝ] (κ → Slot → ℝ), HasStrictFDerivAt N.assess D N.point ∧
     ∀ U, D U = 0 → N.Tangent U

def ProjectLemma := ∀ {ι κ : Type} [Fintype ι] {d : ℕ} (N : Net ι κ d),
   ∃ D : Change d →L[ℝ] (ι → P), HasStrictFDerivAt N.project D 0 ∧
     ∀ c i, D c i = basic c.1 c.2.1 c.2.2 (N.W i)

end
end Four

/- Linearization of the finite collinearity equations. -/
namespace Four
noncomputable section

/-- On an incident line the product rule combines the two variations into
`δb + t * δv`, with the same affinity test as for the original coordinates. -/
private lemma assessComponent {ι κ : Type} [Fintype ι] {d : ℕ} (N : Net ι κ d)
    (i : κ) (k : Slot) :
    ∃ D : (ι → P) →L[ℝ] ℝ, HasStrictFDerivAt (fun p => N.assess p i k) D N.point ∧
      ∀ U, D U = flaw (fun a => (N.W (N.e i a)).1.v)
        (fun a => (U (N.e i a)).2 + N.t i * (U (N.e i a)).1) k := by
  have hp (a : Slot) := hasStrictFDerivAt_apply (𝕜 := ℝ) (N.e i a) N.point
  have hv (a : Slot) := (hp a).fst.sub (hp 0).fst
  have hb (a : Slot) := (hp a).snd.sub (hp 0).snd
  refine ⟨_, ((hv 1).mul (hb k)).sub ((hv k).mul (hb 1)), ?_⟩
  intro U
  obtain ⟨x, hx⟩ := N.along i
  have h (a : Slot) : (N.W (N.e i a)).2 = x - N.t i * (N.W (N.e i a)).1.v :=
    eq_sub_of_add_eq (hx a)
  simp [flaw, h]
  ring

theorem assessLemma : AssessLemma := by
  intro ι κ _ _ d N
  choose D hd hD using assessComponent N
  refine ⟨ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (D i)), ?_, ?_⟩
  · exact (hasStrictFDerivAt_pi (φ := fun i p => N.assess p i)).mpr fun i =>
      (hasStrictFDerivAt_pi (φ := fun k p => N.assess p i k)).mpr (hd i)
  · intro U hU i
    refine (flat_flaw ((N.ord i).injective.ne (by decide : (0 : Slot) ≠ 1))).mpr ?_
    intro k
    rw [← hD i k U]
    exact congrFun (congrFun hU i) k

end
end Four

/- The strict derivative of the finite projection at the identity change. -/
namespace Four
noncomputable section

private lemma project_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (u v : E →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun c => (p + u c) / (1 - v c)) (u + p • v) 0 := by
  have hi : HasStrictFDerivAt (fun c => (1 - v c)⁻¹) v 0 := by
    simpa [Function.comp_def] using
      (hasStrictDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).comp_hasStrictFDerivAt_of_eq
        (0 : E) (v.hasStrictFDerivAt.const_sub 1) (by simp)
  rw [add_comm u]
  simpa [div_eq_mul_inv] using (u.hasStrictFDerivAt.const_add p).fun_mul hi

theorem projectLemma : ProjectLemma := by
  intro ι κ _ d N
  let f (i : ι) : Vec (Ext d) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((dotProductBilin ℝ ℝ).flip (N.col i))
  let X (i : ι) : Change d →L[ℝ] ℝ := (f i).comp (.fst ℝ _ _)
  let Y (i : ι) : Change d →L[ℝ] ℝ :=
    (f i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _))
  let H (i : ι) : Change d →L[ℝ] ℝ :=
    (f i).comp ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _))
  let D (i : ι) := (X i + (N.point i).1 • H i).prod (Y i + (N.point i).2 • H i)
  refine ⟨ContinuousLinearMap.pi D, ?_, fun c i => rfl⟩
  apply hasStrictFDerivAt_pi''
  intro i
  simp_rw [N.project_eq]
  exact (project_coord (N.point i).1 (X i) (H i)).prodMk
    (project_coord (N.point i).2 (Y i) (H i))

end
end Four

/- A realizable rigid net admits a faithful projective image. -/
namespace Four
noncomputable section
open Filter Topology

/-- Dividing two affine coordinates by a common nonvanishing affine coordinate
preserves the collinearity equation, even if the first coordinate becomes constant. -/
private lemma flaw_ratio {v a b c : Slot → ℝ} (ha : Flat v a) (hb : Flat v b)
    (hc : Flat v c) (hn : ∀ k, c k ≠ 0) :
    flaw (fun k => a k / c k) (fun k => b k / c k) = 0 := by
  obtain ⟨x, x', hx⟩ := ha
  obtain ⟨y, y', hy⟩ := hb
  obtain ⟨z, z', hz⟩ := hc
  funext k
  simp only [flaw, Pi.zero_apply]
  field_simp [hn]
  simp only [hx, hy, hz]
  ring

variable {ι κ : Type} {d : ℕ}

private lemma assess_project_zero (N : Net ι κ d) (c : Change d)
    (hc : ∀ i, Net.denom c ⬝ᵥ N.col i ≠ 0) : N.assess (N.project c) = 0 := by
  funext i
  exact flaw_ratio (N.dot_flat i (Pi.single (velIx d) 1 + c.1))
    (N.dot_flat i (Pi.single none 1 + c.2.1)) (N.dot_flat i (Net.denom c))
    (fun k => hc (N.e i k))

private lemma denom_near_zero [Fintype ι] (N : Net ι κ d) :
    ∀ᶠ c : Change d in 𝓝 0, ∀ i, Net.denom c ⬝ᵥ N.col i ≠ 0 := by
  refine eventually_all.2 fun i => ?_
  simp only [Net.denom_dot]
  have h : Continuous (fun c : Change d => 1 - c.2.2 ⬝ᵥ N.col i) :=
    continuous_const.sub (continuous_snd.snd.dotProduct continuous_const)
  exact h.continuousAt.eventually_ne (by simp)

private lemma assess_plain (N : Net ι κ d) {w : ι → P} (hw : Plain N.e w) :
    N.assess w = 0 := by
  funext i k
  obtain ⟨p, hp⟩ := hw.2.1 i
  have h (j : Slot) : (w (N.e i j)).2 = p.2 - p.1 * (w (N.e i j)).1 :=
    eq_sub_of_add_eq (hp j).symm
  simp only [Net.assess, flaw, h, Pi.zero_apply]
  ring

theorem faithfulLemma (ha : AssessLemma) (hp : ProjectLemma) : FaithfulLemma := by
  intro ι κ _ _ d N hRigid hReal
  obtain ⟨A, hA, hT⟩ := ha N
  obtain ⟨B, hB, hBasic⟩ := hp N
  have hker : LinearMap.ker A.toLinearMap ≤ LinearMap.range B.toLinearMap := by
    intro U hU
    obtain ⟨a, b, h, _, hU'⟩ := hRigid.2 U (hT U hU)
    refine ⟨(a, b, h), ?_⟩
    funext i
    exact (hBasic (a, b, h) i).trans (hU' i).symm
  -- Restrict the local parametrization to changes with no poles on the net.
  have hs : {c : Change d | ∀ i, Net.denom c ⬝ᵥ N.col i ≠ 0} ∈ 𝓝 0 := denom_near_zero N
  have hz : ∀ᶠ c in 𝓝 (0 : Change d), N.assess (N.project c) = 0 :=
    (denom_near_zero N).mono (assess_project_zero N)
  have hloc := local_surj_zero (L := A) N.assess N.project 0
    (by rw [N.project_zero]; exact hA) hB hz hker hs
  rw [N.project_zero] at hloc
  -- A nearby plain realization is a zero, so has a projective preimage.
  obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.mp hReal).and_eventually hloc).exists
  change Plain N.e w at hw
  obtain ⟨c, hc, rfl⟩ := hw' (assess_plain N hw)
  exact ⟨Pi.single (velIx d) 1 + c.1, Pi.single none 1 + c.2.1, Net.denom c,
    hc, hw.1, hw.2.2⟩

end
end Four

/- Projective data of finite patches. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- A family of lifts supplied with an actual projection and infinitesimal field rigidity. -/
def Pinned {ι J : Type} [Fintype J] (u : ι → Vec J) := Faithful u ∧ TangentField u

def RareLemma := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ {ι κ J : Type} [Fintype ι] [Fintype J]
  (u : ι → Vec J), Faithful u → ∀ (n : ℕ), N ≤ n → Fintype.card ι ≤ n →
  ∀ (S : Finset κ) (i j k : κ → ι), Set.InjOn (fun a => (i a,j a)) (S : Set κ) →
    ∀ p q r : ι → ℝ, (∀ a ∈ S, p (i a) ≠ 0 ∧ q (j a) ≠ 0 ∧ r (k a) ≠ 0 ∧
      p (i a) • u (i a) + q (j a) • u (j a) = r (k a) • u (k a)) →
    (S.card:ℝ) < δ * (n:ℝ)^2

/-- Lifts at fixed, unscaled intercepts. -/
def pointLift (d : ℕ) (l : Wire) := lift d l.deck

namespace Scene

def Secured (d : ℕ) (L : Finset Wire) := Pinned (fun l : ↥L => pointLift d l)
variable {g : ℝ}

def SecureLemma := ∀ {g r : ℝ} {μ : Law g} {d : ℕ} {x : Scene g} {L : ℕ → Finset Wire},
  0 < g → Price g r → Maximal μ r d → x.Regular μ d L →
    ∀ᶠ n : ℕ in atTop, Secured d (L n)
end Scene
end
end Four

/- Sparsity of additive relations between nonzero rescalings of faithful lifts. -/
namespace Four
noncomputable section
open Finset

namespace Rare
variable {ι J : Type} [Fintype J] {u : ι → Vec J}

private lemma shadow_scale (a b c v : Vec J) {t : ℝ} (ht : t ≠ 0) :
    shadow a b c (t • v) = shadow a b c v := by
  simp only [shadow, dotProduct_smul, smul_eq_mul, mul_div_mul_left _ _ ht]

private lemma same_index {a b c : Vec J}
    (hinj : Function.Injective (fun i => (shadow a b c (u i)).1))
    {i j : ι} {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (he : r • u i = s • u j) : i = j := by
  apply hinj
  change (shadow a b c (u i)).1 = (shadow a b c (u j)).1
  rw [← shadow_scale a b c (u i) hr, he, shadow_scale a b c (u j) hs]

private lemma pair_hits {l m : P} (hne : l.1 ≠ m.1) : ∃ z, Hits l z ∧ Hits m z := by
  let t := (m.2 - l.2) / (l.1 - m.1)
  refine ⟨(t, l.2 + t * l.1), rfl, ?_⟩
  change l.2 + t * l.1 = m.2 + t * m.1
  have ht : t * (l.1 - m.1) = m.2 - l.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  linear_combination ht

/-- Incidence with a fixed point pulls back to a homogeneous linear equation. -/
private lemma hits_iff (a b : Vec J) (z : P) {c w : Vec J} (hc : c ⬝ᵥ w ≠ 0) :
    Hits (shadow a b c w) z ↔ (z.2 • c - (b + z.1 • a)) ⬝ᵥ w = 0 := by
  simp only [Hits, shadow, ← mul_div_assoc, ← add_div, eq_div_iff hc, sub_dotProduct,
    add_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero]

/-- A linear equation holding at two distinct indices holds on the whole progression. -/
private lemma progression_zero {v x d : Vec J} {m n : ℕ} (hmn : m ≠ n)
    (hm : v ⬝ᵥ (x + m • d) = 0) (hn : v ⬝ᵥ (x + n • d) = 0) (k : ℕ) :
    v ⬝ᵥ (x + k • d) = 0 := by
  simp only [dotProduct_add, dotProduct_smul, nsmul_eq_mul _ (_ : ℝ)] at hm hn ⊢
  have hmn' : (m : ℝ) ≠ n := by exact_mod_cast hmn
  have hd : v ⬝ᵥ d = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hmn')
    linear_combination hm - hn
  rw [hd, mul_zero, add_zero] at hm ⊢
  exact hm

private lemma progression_bound (hu : Faithful u) (p : ι → ℝ) (I : Finset ι)
    (hp : ∀ i ∈ I, p i ≠ 0) (x d : Vec J) (hd : d ≠ 0) (s : Finset ℕ)
    (hs : ∀ j ∈ s, x + j • d ∈ I.image fun i => p i • u i) : s.card ≤ 4 := by
  obtain ⟨a, b, c, hc, hinj, hfive⟩ := hu
  by_contra! hb
  obtain ⟨e⟩ : Nonempty (Fin 5 ↪ ↥s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt hb)
  let n (t : Fin 5) : ℕ := e t
  have hn : Function.Injective n := Subtype.val_injective.comp e.injective
  choose h hmem heq using fun t : Fin 5 => mem_image.mp (hs (n t) (e t).property)
  have hh : Function.Injective h := by
    intro l m he
    have hlm : (n l : ℝ) • d = (n m : ℝ) • d := by
      simp only [Nat.cast_smul_eq_nsmul]
      apply add_left_cancel (a := x)
      rw [← heq l, ← heq m, he]
    exact hn (Nat.cast_inj.mp (smul_left_injective ℝ hd hlm))
  obtain ⟨z, hl, hm⟩ := pair_hits ((hinj.comp hh).ne (by decide : (0 : Fin 5) ≠ 1))
  apply hfive h hh
  refine ⟨z, ?_⟩
  have hit (t : Fin 5) : Hits (shadow a b c (u (h t))) z ↔
      (z.2 • c - (b + z.1 • a)) ⬝ᵥ (x + n t • d) = 0 := by
    rw [hits_iff a b z (hc _), ← heq t, dotProduct_smul, smul_eq_mul, mul_eq_zero,
      or_iff_right (hp _ (hmem t))]
  exact fun t => (hit t).mpr (progression_zero (hn.ne zero_ne_one)
    ((hit 0).mp hl) ((hit 1).mp hm) _)

end Rare

open Rare in
/-- Distinct vertex pairs give distinct additive pairs in the three scaled images. -/
theorem rareLemma : RareLemma := by
  classical
  intro δ hδ
  obtain ⟨N, hN⟩ := additive_bound δ hδ
  refine ⟨N, ?_⟩
  intro ι κ J _ _ u hu n hn hι S i j k hij p q r h
  let V (f : κ → ι) (t : ι → ℝ) := (S.image f).image fun l => t l • u l
  have size (f : κ → ι) (t : ι → ℝ) : (V f t).card ≤ n :=
    card_image_le.trans ((card_le_univ _).trans hι)
  have mem (f : κ → ι) (t : ι → ℝ) {l : κ} (hl : l ∈ S) : t (f l) • u (f l) ∈ V f t :=
    mem_image_of_mem _ (mem_image_of_mem _ hl)
  have hp : ∀ l ∈ S.image i, p l ≠ 0 := by
    intro l hl
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
    exact (h m hm).1
  have hb := hN hn (V i p) (V j q) (V k r) (size i p) (size j q) (size k r)
    (progression_bound hu p _ hp)
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) hb
  refine card_le_card_of_injOn (fun l => (p (i l) • u (i l), q (j l) • u (j l))) ?_ ?_
  · intro l hl
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem i p hl, mem j q hl⟩, ?_⟩
    change p (i l) • u (i l) + q (j l) • u (j l) ∈ V k r
    rw [(h l hl).2.2.2]
    exact mem k r hl
  · obtain ⟨a, b, c, _, hinj, _⟩ := hu
    intro l hl m hm he
    obtain ⟨hi, hj⟩ := Prod.mk.inj he
    exact hij hl hm (Prod.ext (same_index hinj (h l hl).1 (h m hm).1 hi)
      (same_index hinj (h l hl).2.1 (h m hm).2.1 hj))

end
end Four

/- Restriction and changes of lift coordinates for pinned families. -/
namespace Four
noncomputable section
open Filter

variable {ι κ J : Type} [Fintype J] {u : ι → Vec J}

lemma Pinned.sub (h : Pinned u) (f : κ → ι) (hf : Function.Injective f) :
    Pinned (fun j => u (f j)) := by
  constructor
  · obtain ⟨a, b, c, hc, hi, h5⟩ := h.1
    exact ⟨a, b, c, fun j => hc (f j), hi.comp hf, fun g hg => h5 (f ∘ g) (hf.comp hg)⟩
  · intro D
    obtain ⟨M, q, hM⟩ := h.2 D
    exact ⟨M, q ∘ f, fun j => hM (f j)⟩

/-- The derivative of a row of a coordinate change includes the derivatives
of the row coefficients, but preserves the scalar term on the column. -/
private lemma deriv_row (D : Derivation ℚ ℝ ℝ) {v : Vec J} {M : J → Vec J} {q : ℝ}
    (h : ∀ k, D (v k) = M k ⬝ᵥ v + q * v k) (a : Vec J) :
    D (a ⬝ᵥ v) = ((D ∘ a) + ∑ k, a k • M k) ⬝ᵥ v + q * (a ⬝ᵥ v) := by
  rw [add_dotProduct, sum_dotProduct]
  change D (∑ k, a k * v k) = (∑ k, D (a k) * v k) + _ + q * (∑ k, a k * v k)
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D.leibniz, h, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

lemma Pinned.map (h : Pinned u) (T : Vec J ≃ₗ[ℝ] Vec J) :
    Pinned (fun i => T (u i)) := by
  classical
  -- Compose each linear functional with the inverse change of coordinates.
  let R (a : Vec J) := Matrix.vecMul a (LinearMap.toMatrix' T.symm.toLinearMap)
  have hR (a v : Vec J) : R a ⬝ᵥ T v = a ⬝ᵥ v := by
    unfold R
    rw [← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  constructor
  · obtain ⟨a, b, c, hf⟩ := h.1
    refine ⟨R a, R b, R c, ?_⟩
    simpa only [shadow, hR] using hf
  · intro D
    obtain ⟨M, q, hM⟩ := h.2 D
    let A : J → Vec J := LinearMap.toMatrix' T.toLinearMap
    have hA (v : Vec J) (j : J) : T v j = A j ⬝ᵥ v :=
      congrFun (LinearMap.toMatrix'_mulVec T.toLinearMap v).symm j
    refine ⟨fun j => R ((D ∘ A j) + ∑ k, A j k • M k), q, fun i j => ?_⟩
    simpa only [hR, hA] using deriv_row D (hM i) (A j)

namespace Scene

/-- Change only the intercept coordinate. The unit and velocity coordinates
allow a translation of the underlying scene as well as a dilation. -/
private def changeIntercept (d : ℕ) (c t x : ℝ) (hc : c ≠ 0) :
    Vec (Ext d) ≃ₗ[ℝ] Vec (Ext d) where
  toFun v := fun
    | none => c * v none + t * v (velIx d) - x * v (unitIx d)
    | some j => v (some j)
  invFun v := fun
    | none => (v none + x * v (unitIx d) - t * v (velIx d)) / c
    | some j => v (some j)
  map_add' v w := by
    funext j
    cases j with
    | none => simp only [Pi.add_apply]; ring
    | some j => rfl
  map_smul' r v := by
    funext j
    cases j with
    | none => simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
    | some j => rfl
  left_inv v := by
    funext j
    cases j with
    | none => simp [velIx, unitIx, mul_div_cancel_left₀ _ hc]
    | some j => rfl
  right_inv v := by
    funext j
    cases j with
    | none => simp [velIx, unitIx, mul_div_cancel₀ _ hc]
    | some j => rfl

private lemma changeIntercept_lift (d : ℕ) (c t x : ℝ) (hc : c ≠ 0) (s : Deck) :
    changeIntercept d c t x hc (lift d s) = lift d (s.1, c * s.2 + t * s.1.v - x) := by
  funext j
  cases j with
  | none =>
    change c * s.2 + t * s.1.v - x * 1 = c * s.2 + t * s.1.v - x
    rw [mul_one]
  | some j => rfl

theorem secureLemma (hf : FaithfulLemma) : SecureLemma := by
  intro g r μ d x L hg hp hm hx
  filter_upwards [rigidity hg hp hm hx, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨N, hN, _, hr, he⟩ := hn
  have h : Pinned N.col := ⟨hf N hr he, fieldLemma N hr⟩
  have hc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  simpa only [Secured, pointLift, Net.col, hN, changeIntercept_lift, dataAt, Wire.deck,
    zero_mul, add_zero, sub_zero, mul_div_cancel₀ _ hc] using h.map (changeIntercept d n 0 0 hc)

lemma Secured.sub {d : ℕ} {L M : Finset Wire} (h : Secured d L) (hs : M ⊆ L) :
    Secured d M := by
  exact Pinned.sub h (fun l : ↥M => ⟨l.val, hs l.property⟩)
    (fun _ _ he => Subtype.ext (congrArg (fun l : ↥L => l.val) he))

open scoped Classical in
lemma Secured.unshift {d : ℕ} {L : Finset Wire} (h : Secured d L) (i : Z) :
    Secured d (L.image (Wire.move i)) := by
  let f : ↥(L.image (Wire.move i)) → ↥L := fun l => ⟨l.val.move (-i), by
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp l.property
    simpa [← he] using hw⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (Wire.move_inj (-i) (congrArg Subtype.val he))
  let T := changeIntercept d 1 (up i).1 (up i).2 one_ne_zero
  have hT (w : Wire) : T (pointLift d w) = pointLift d (Wire.move i w) := by
    unfold T pointLift
    rw [changeIntercept_lift, one_mul]
    rfl
  simpa only [Secured, hT, f, Wire.move_move, add_neg_cancel, Wire.move_zero] using
    (Pinned.sub h f hf).map T

end Scene
end
end Four

/- Faithful, infinitesimally rigid projective lifts on large cores. -/
namespace Four.Scene

theorem secure : SecureLemma :=
  secureLemma (faithfulLemma assessLemma projectLemma)

end Four.Scene
