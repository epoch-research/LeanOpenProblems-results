import Mathlib
import Submission.HN11.C4Rim

/-!
# A stationary and rotation-invariant law on plane colorings

`P2Analytic.Ω k` is the compact product of copies of `Fin k` indexed by `ℂ`, with
its Borel σ-algebra. `P2Analytic.law c` is a regular Borel probability measure on
this product. It is invariant under `S z` and `T u` for each fixed parameter. If `c` is
proper, every configuration in the topological support is proper: see `ae_proper`. No regularity
of `c`, or of the orbit map as a function of the group parameters, is assumed.
-/

noncomputable section
namespace P2Analytic

/-! ### Invariant means on arbitrary bounded functions

This subsection reproduces the bounded-mean construction of `HNLocalIntegral.lean`
(shared f-50) through `invariantMean_translate`, namespaced here so this module is
standalone and can coexist with the full original. It uses no measurability.
-/
namespace HNLocalIntegral
open Set Function Filter Topology

/-- Bounded real functions, with no regularity hypothesis. -/
def bounded (X : Type*) : Submodule ℝ (X → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hf⟩ ⟨D, hg⟩
    exact ⟨C + D, fun x ↦ (abs_add_le _ _).trans (add_le_add (hf x) (hg x))⟩
  smul_mem' := by
    rintro c f ⟨C, hf⟩
    exact ⟨|c| * C, fun x ↦ (abs_mul c (f x)).le.trans
      (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c))⟩

abbrev BoundedFun (X : Type*) := ↥(bounded X)

namespace BoundedFun
variable {X Y : Type*}
instance : CoeFun (BoundedFun X) (fun _ ↦ X → ℝ) := ⟨Subtype.val⟩

@[ext] theorem ext {f g : BoundedFun X} (h : ∀ x, f x = g x) : f = g := Subtype.ext (funext h)

@[simp] theorem add_apply (f g : BoundedFun X) (x : X) : (f + g) x = f x + g x := rfl
@[simp] theorem smul_apply (c : ℝ) (f : BoundedFun X) (x : X) : (c • f) x = c * f x := rfl

theorem exists_bound (f : BoundedFun X) : ∃ C : ℝ, ∀ x, |f x| ≤ C := f.property

/-- The constant bounded function. -/
def const (X : Type*) (c : ℝ) : BoundedFun X := ⟨fun _ ↦ c, |c|, fun _ ↦ le_rfl⟩

@[simp] theorem const_apply (c : ℝ) (x : X) : const X c x = c := rfl

/-- Pullback of bounded functions along an arbitrary map. -/
def pull (p : Y → X) : BoundedFun X →ₗ[ℝ] BoundedFun Y where
  toFun f := ⟨fun y ↦ f (p y), by obtain ⟨C, h⟩ := f.exists_bound; exact ⟨C, fun y ↦ h (p y)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Translation convention: `translate g f x = f (x + g)`. -/
def translate [Add X] (g : X) : BoundedFun X →ₗ[ℝ] BoundedFun X := pull (· + g)

@[simp] theorem translate_apply [Add X] (g : X) (f : BoundedFun X) (x : X) :
    translate g f x = f (x + g) := rfl
end BoundedFun

/-- A normalized positive real-linear functional on all bounded functions. -/
structure Mean (X : Type*) where
  L : BoundedFun X →ₗ[ℝ] ℝ
  map_const (c : ℝ) : L (BoundedFun.const X c) = c
  nonneg (f : BoundedFun X) : (∀ x, 0 ≤ f x) → 0 ≤ L f

namespace Mean
variable {X I : Type*}

theorem mono (m : Mean X) {f g : BoundedFun X} (h : ∀ x, f x ≤ g x) : m.L f ≤ m.L g := by
  have ht := m.nonneg (g - f) (fun x ↦ sub_nonneg.mpr (h x))
  rwa [map_sub, sub_nonneg] at ht

theorem abs_le (m : Mean X) {f : BoundedFun X} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |m.L f| ≤ C := by
  apply _root_.abs_le.mpr
  constructor
  · rw [← m.map_const (-C)]
    exact m.mono (fun x ↦ (_root_.abs_le.mp (h x)).1)
  · rw [← m.map_const C]
    exact m.mono (fun x ↦ (_root_.abs_le.mp (h x)).2)

private def sample (k : I → Mean X) : BoundedFun X →ₗ[ℝ] BoundedFun I where
  toFun f := ⟨fun i ↦ (k i).L f, by obtain ⟨C, h⟩ := f.exists_bound; exact ⟨C, fun i ↦ (k i).abs_le h⟩⟩
  map_add' f g := BoundedFun.ext fun i ↦ (k i).L.map_add f g
  map_smul' c f := BoundedFun.ext fun i ↦ (k i).L.map_smul c f

/-- Take a mean of a family of means. -/
private def bind (m : Mean I) (k : I → Mean X) : Mean X where
  L := m.L.comp (sample k)
  map_const c := by
    change m.L (sample k (BoundedFun.const X c)) = c
    rw [show sample k (BoundedFun.const X c) = BoundedFun.const I c from
      BoundedFun.ext (fun i ↦ (k i).map_const c), m.map_const]
  nonneg f h := m.nonneg _ (fun i ↦ (k i).nonneg f h)

private theorem ultra_tendsto (U : Ultrafilter X) (f : BoundedFun X) :
    Tendsto f U (𝓝 ((U : Filter X).limUnder f)) := by
  obtain ⟨C, h⟩ := f.exists_bound
  apply tendsto_nhds_limUnder
  have hm : Icc (-C) C ∈ U.map f := by
    change ∀ᶠ x in (U : Filter X), f x ∈ Icc (-C) C
    exact Eventually.of_forall fun x ↦ _root_.abs_le.mp (h x)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, by simpa only [Tendsto, Ultrafilter.coe_map] using hx⟩

/-- Every ultrafilter gives a mean by taking limits in bounded closed intervals. -/
private def ultra (U : Ultrafilter X) : Mean X where
  L := {
    toFun := fun f ↦ (U : Filter X).limUnder f
    map_add' := fun f g ↦ ((ultra_tendsto U f).add (ultra_tendsto U g)).limUnder_eq
    map_smul' := fun c f ↦ ((ultra_tendsto U f).const_mul c).limUnder_eq }
  map_const _ := tendsto_const_nhds.limUnder_eq
  nonneg f h := ge_of_tendsto' (ultra_tendsto U f) h

private def blockMean (n : ℕ) : Mean ℕ where
  L := {
    toFun := fun f ↦ (∑ i ∈ Finset.range (n+1), f i) / ((n+1 : ℕ) : ℝ)
    map_add' := fun f g ↦ by
      change (∑ i ∈ _, (f i + g i)) / _ = _
      rw [Finset.sum_add_distrib, add_div]
    map_smul' := fun c f ↦ by
      change (∑ i ∈ _, c * f i) / _ = c * _
      rw [← Finset.mul_sum, mul_div_assoc] }
  map_const c := by
    change (∑ _i ∈ Finset.range (n+1), c) / _ = c
    simp [mul_div_cancel_left₀, ne_of_gt (show 0 < (n : ℝ) + 1 by positivity)]
  nonneg f h := div_nonneg (Finset.sum_nonneg (fun i _ ↦ h i)) (by positivity)

private def natU : Ultrafilter ℕ := Ultrafilter.of atTop
private def cesaro : Mean ℕ := (ultra natU).bind blockMean

private theorem cesaro_tendsto (f : BoundedFun ℕ) :
    Tendsto (fun n ↦ (blockMean n).L f) natU (𝓝 (cesaro.L f)) := ultra_tendsto _ (sample blockMean f)

/-- The two Cesàro averages after a unit shift differ by just the two end terms divided
by the length. Consequently their ultralimits coincide for every bounded sequence. -/
private theorem cesaro_shift (f : BoundedFun ℕ) :
    cesaro.L (BoundedFun.translate 1 f) = cesaro.L f := by
  set g := BoundedFun.translate 1 f
  have he (n : ℕ) : (blockMean n).L g - (blockMean n).L f = (f (n+1) - f 0) / ((n+1 : ℕ) : ℝ) := by
    change (∑ i ∈ Finset.range (n+1), f (i+1)) / _ - (∑ i ∈ Finset.range (n+1), f i) / _ = _
    rw [← sub_div]
    congr 1
    linarith only [Finset.sum_range_succ f (n+1), Finset.sum_range_succ' f (n+1)]
  obtain ⟨C, hC⟩ := f.exists_bound
  have hz : Tendsto (fun n ↦ (blockMean n).L g - (blockMean n).L f) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs, he, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    apply squeeze_zero (fun _ ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add (hC (n+1)) (hC 0))) (by positivity))
    exact (tendsto_const_div_atTop_nhds_zero_nat (C+C)).comp (tendsto_add_atTop_nat 1)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((cesaro_tendsto g).sub (cesaro_tendsto f))
    (hz.mono_left (Ultrafilter.of_le _)))

variable {G : Type*} [AddCommMonoid G]

/-- Invariance of a mean under one specified translation. -/
def Invariant (m : Mean G) (g : G) : Prop := ∀ f, m.L (BoundedFun.translate g f) = m.L f

private def shifted (m : Mean G) (g : G) : Mean G where
  L := m.L.comp (BoundedFun.translate g)
  map_const := m.map_const
  nonneg _ h := m.nonneg _ (fun x ↦ h (x+g))

private def adjoin (m : Mean G) (g : G) : Mean G := cesaro.bind (fun n : ℕ ↦ m.shifted (n • g))

private theorem adjoin_self (m : Mean G) (g : G) : (adjoin m g).Invariant g := by
  intro f
  let k := fun n : ℕ ↦ m.shifted (n • g)
  change cesaro.L (sample k (BoundedFun.translate g f)) = cesaro.L (sample k f)
  rw [← cesaro_shift (sample k f)]
  apply congrArg cesaro.L
  apply BoundedFun.ext
  intro n
  apply congrArg m.L
  exact BoundedFun.ext fun x ↦ by simp [succ_nsmul, add_assoc]

private theorem adjoin_preserves (m : Mean G) (g h : G) (hh : m.Invariant h) :
    (adjoin m g).Invariant h := by
  intro f
  apply congrArg cesaro.L
  apply BoundedFun.ext
  intro n
  change m.L (BoundedFun.translate (n • g) (BoundedFun.translate h f)) = m.L (BoundedFun.translate (n • g) f)
  rw [← hh (BoundedFun.translate (n • g) f)]
  apply congrArg m.L
  exact BoundedFun.ext fun x ↦ by simp [add_right_comm]

private theorem finite_invariant (s : Finset G) : ∃ m : Mean G, ∀ g ∈ s, m.Invariant g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ultra (pure 0), by simp⟩
  | @insert g s _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨adjoin m g, fun h hh ↦ (Finset.mem_insert.mp hh).elim
      (fun e ↦ e ▸ adjoin_self m g) (fun hs ↦ adjoin_preserves m g h (hm h hs))⟩

end Mean

/-- A normalized positive translation-invariant mean, on any additive commutative monoid. -/
def invariantMean (G : Type*) [AddCommMonoid G] : Mean G :=
  (Mean.ultra (Ultrafilter.of (atTop : Filter (Finset G)))).bind (fun s ↦ (Mean.finite_invariant s).choose)

theorem invariantMean_translate {G : Type*} [AddCommMonoid G] (g : G) (f : BoundedFun G) :
    (invariantMean G).L (BoundedFun.translate g f) = (invariantMean G).L f := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset G))
  let k := fun s : Finset G ↦ (Mean.finite_invariant s).choose
  have h : (fun s ↦ (k s).L (BoundedFun.translate g f)) =ᶠ[(U : Filter (Finset G))] (fun s ↦ (k s).L f) := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({g} : Finset G)] with s hs
    exact (Mean.finite_invariant s).choose_spec g (hs (by simp)) f
  exact ((Mean.ultra_tendsto U (Mean.sample k f)).congr' h.symm).limUnder_eq

end HNLocalIntegral

/-! ### The Borel configuration space and its coordinate actions -/

open Set MeasureTheory
open scoped CompactlySupported

/-- The configuration space. The type synonym distinguishes its full Borel σ-algebra from the
coordinate σ-algebra normally selected on an uncountable function space. -/
def Ω (k : ℕ) := ℂ → Fin k

instance (k : ℕ) : TopologicalSpace (Ω k) := inferInstanceAs (TopologicalSpace (ℂ → Fin k))
instance (k : ℕ) : CompactSpace (Ω k) := inferInstanceAs (CompactSpace (ℂ → Fin k))
instance (k : ℕ) : T2Space (Ω k) := inferInstanceAs (T2Space (ℂ → Fin k))
instance (k : ℕ) : MeasurableSpace (Ω k) := borel (Ω k)
instance (k : ℕ) : BorelSpace (Ω k) := ⟨rfl⟩

variable {k : ℕ}

@[continuity, fun_prop] theorem continuous_eval (x : ℂ) : Continuous (fun ω : Ω k ↦ ω x) :=
  continuous_apply x

@[fun_prop] theorem measurable_eval (x : ℂ) : Measurable (fun ω : Ω k ↦ ω x) :=
  (continuous_eval x).measurable

/-- Translate a configuration by pullback along `x ↦ x + z`. -/
def S (z : ℂ) (ω : Ω k) : Ω k := fun x ↦ ω (x + z)

/-- Rotate a configuration by pullback along multiplication by `u⁻¹`. -/
def T (u : Circle) (ω : Ω k) : Ω k := fun x ↦ ω ((↑(u⁻¹) : ℂ) * x)

@[simp] theorem S_apply (z : ℂ) (ω : Ω k) (x : ℂ) : S z ω x = ω (x + z) := rfl
@[simp] theorem T_apply (u : Circle) (ω : Ω k) (x : ℂ) :
    T u ω x = ω ((↑(u⁻¹) : ℂ) * x) := rfl

@[continuity, fun_prop] theorem continuous_S (z : ℂ) : Continuous (S (k := k) z) :=
  continuous_pi fun x ↦ continuous_eval (x + z)

@[continuity, fun_prop] theorem continuous_T (u : Circle) : Continuous (T (k := k) u) :=
  continuous_pi fun x ↦ continuous_eval ((↑(u⁻¹) : ℂ) * x)

@[fun_prop] theorem measurable_S (z : ℂ) : Measurable (S (k := k) z) := (continuous_S z).measurable
@[fun_prop] theorem measurable_T (u : Circle) : Measurable (T (k := k) u) := (continuous_T u).measurable

/-- The translation homeomorphism of the configuration space for fixed `z`. -/
def SHomeomorph (z : ℂ) : Ω k ≃ₜ Ω k where
  toFun := S z
  invFun := S (-z)
  left_inv ω := by funext x; simp [S]
  right_inv ω := by funext x; simp [S]
  continuous_toFun := continuous_S z
  continuous_invFun := continuous_S (-z)

/-- The rotation homeomorphism of the configuration space for fixed `u`. -/
def THomeomorph (u : Circle) : Ω k ≃ₜ Ω k where
  toFun := T u
  invFun := T u⁻¹
  left_inv ω := by funext x; simp [T]
  right_inv ω := by funext x; simp [T]
  continuous_toFun := continuous_T u
  continuous_invFun := continuous_T u⁻¹


@[simp] theorem S_zero (ω : Ω k) : S 0 ω = ω := by funext x; simp
@[simp] theorem T_one (ω : Ω k) : T 1 ω = ω := by funext x; simp

theorem S_add (z w : ℂ) (ω : Ω k) : S (z + w) ω = S z (S w ω) := by
  funext x; simp [add_assoc]

theorem T_mul (u v : Circle) (ω : Ω k) : T (u * v) ω = T u (T v ω) := by
  funext x; simp [mul_assoc]

/-- Conjugation of configuration translations by configuration rotations. -/
theorem T_S (u : Circle) (z : ℂ) (ω : Ω k) : T u (S z ω) = S ((u : ℂ) * z) (T u ω) := by
  funext x; simp [mul_add]

/-! ### An iterated mean on continuous observables

For angle `r` and displacement `a`, sample the entire configuration
`x ↦ c (r*x + a)`. We average in `a` first and then in `r`: a configuration
translation changes `a` by `r*z`, whereas a configuration rotation changes only `r`.
-/

open HNLocalIntegral

private def orbit (c : ℂ → Fin k) (r : Additive Circle) (a : ℂ) : Ω k :=
  fun x ↦ c ((r.toMul : ℂ) * x + a)

private def planeSample (c : ℂ → Fin k) (r : Additive Circle) :
    C_c(Ω k, ℝ) →ₗ[ℝ] BoundedFun ℂ where
  toFun F := ⟨fun a ↦ F (orbit c r a), ‖F.toContinuousMap‖,
    fun a ↦ F.toContinuousMap.norm_coe_le_norm (orbit c r a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def angleSample (c : ℂ → Fin k) : C_c(Ω k, ℝ) →ₗ[ℝ] BoundedFun (Additive Circle) where
  toFun F := ⟨fun r ↦ (invariantMean ℂ).L (planeSample c r F), ‖F.toContinuousMap‖,
    fun r ↦ (invariantMean ℂ).abs_le (fun a ↦ F.toContinuousMap.norm_coe_le_norm (orbit c r a))⟩
  map_add' F G := BoundedFun.ext fun r ↦ ((invariantMean ℂ).L.comp (planeSample c r)).map_add F G
  map_smul' b F := BoundedFun.ext fun r ↦ ((invariantMean ℂ).L.comp (planeSample c r)).map_smul b F

private def functional (c : ℂ → Fin k) : C_c(Ω k, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ ((invariantMean (Additive Circle)).L.comp (angleSample c)) fun F hF ↦
    (invariantMean (Additive Circle)).nonneg _ fun r ↦
      (invariantMean ℂ).nonneg (planeSample c r F) fun a ↦ hF (orbit c r a)

private theorem functional_of_const_on_orbit (c : ℂ → Fin k) (F : C_c(Ω k, ℝ)) (b : ℝ)
    (h : ∀ r a, F (orbit c r a) = b) : functional c F = b := by
  change (invariantMean (Additive Circle)).L (angleSample c F) = b
  rw [← (invariantMean (Additive Circle)).map_const b]
  apply congrArg (invariantMean (Additive Circle)).L
  refine BoundedFun.ext fun r ↦ ?_
  change (invariantMean ℂ).L (planeSample c r F) = b
  rw [← (invariantMean ℂ).map_const b]
  exact congrArg (invariantMean ℂ).L (BoundedFun.ext (h r))

/-- A regular Borel law on plane configurations, built from any coloring (even a nonmeasurable
one) by the Riesz representation theorem. Properness is needed only for the unit-edge law. -/
def law (c : ℂ → Fin k) : Measure (Ω k) := RealRMK.rieszMeasure (functional c)

instance lawRegular (c : ℂ → Fin k) : (law c).Regular := RealRMK.regular_rieszMeasure _

instance lawIsProbabilityMeasure (c : ℂ → Fin k) : IsProbabilityMeasure (law c) := by
  apply isProbabilityMeasure_iff_real.mpr
  let F : C_c(Ω k, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have h : ∫ _ : Ω k, (1 : ℝ) ∂law c = 1 :=
    (RealRMK.integral_rieszMeasure (functional c) F).trans
      (functional_of_const_on_orbit c F 1 fun _ _ ↦ rfl)
  simpa using h

/-! ### Invariance of the Riesz measure -/

private def pullTest (e : Ω k ≃ₜ Ω k) (F : C_c(Ω k, ℝ)) : C_c(Ω k, ℝ) :=
  ⟨F.toContinuousMap.comp ⟨e, e.continuous⟩, HasCompactSupport.of_compactSpace _⟩

/-- Riesz uniqueness applies on the full Borel σ-algebra: both the original measure
and its image by a homeomorphism are regular, even on this nonmetrizable product. -/
private theorem measurePreserving_of_functional (c : ℂ → Fin k) (e : Ω k ≃ₜ Ω k)
    (he : ∀ F, functional c (pullTest e F) = functional c F) :
    MeasurePreserving e (law c) (law c) where
  measurable := e.measurable
  map_eq := by
    have : ((law c).map e).Regular := Measure.Regular.map e
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro F
    calc
      _ = ∫ x, F (e x) ∂law c := integral_map_equiv e.toMeasurableEquiv F
      _ = _ := (RealRMK.integral_rieszMeasure (functional c) (pullTest e F)).trans
        ((he F).trans (RealRMK.integral_rieszMeasure (functional c) F).symm)

private theorem S_orbit (c : ℂ → Fin k) (r : Additive Circle) (a z : ℂ) :
    S z (orbit c r a) = orbit c r (a + (r.toMul : ℂ) * z) := by
  funext x
  change c ((r.toMul : ℂ) * (x + z) + a) = c ((r.toMul : ℂ) * x + (a + (r.toMul : ℂ) * z))
  rw [mul_add, add_right_comm, add_assoc]

private theorem T_orbit (c : ℂ → Fin k) (r : Additive Circle) (a : ℂ) (u : Circle) :
    T u (orbit c r a) = orbit c (r + Additive.ofMul u⁻¹) a := by
  funext x
  change c ((r.toMul : ℂ) * ((↑(u⁻¹) : ℂ) * x) + a) =
    c (((r.toMul : ℂ) * (↑(u⁻¹) : ℂ)) * x + a)
  rw [mul_assoc]

/-- Each fixed configuration translation preserves the law. -/
theorem measurePreserving_S (c : ℂ → Fin k) (z : ℂ) :
    MeasurePreserving (S z) (law c) (law c) := by
  apply measurePreserving_of_functional c (SHomeomorph z)
  intro F
  apply congrArg (invariantMean (Additive Circle)).L
  refine BoundedFun.ext fun r ↦ ?_
  change (invariantMean ℂ).L (planeSample c r (pullTest (SHomeomorph z) F)) =
    (invariantMean ℂ).L (planeSample c r F)
  rw [← invariantMean_translate ((r.toMul : ℂ) * z) (planeSample c r F)]
  apply congrArg (invariantMean ℂ).L
  exact BoundedFun.ext fun a ↦ congrArg F (S_orbit c r a z)

/-- Each fixed configuration rotation preserves the law. -/
theorem measurePreserving_T (c : ℂ → Fin k) (u : Circle) :
    MeasurePreserving (T u) (law c) (law c) := by
  apply measurePreserving_of_functional c (THomeomorph u)
  intro F
  change (invariantMean (Additive Circle)).L (angleSample c (pullTest (THomeomorph u) F)) =
    (invariantMean (Additive Circle)).L (angleSample c F)
  rw [← invariantMean_translate (Additive.ofMul u⁻¹) (angleSample c F)]
  apply congrArg (invariantMean (Additive Circle)).L
  refine BoundedFun.ext fun r ↦ ?_
  apply congrArg (invariantMean ℂ).L
  exact BoundedFun.ext fun a ↦ congrArg F (T_orbit c r a u)

/-! ### Unit edges -/

/-- A two-site color coincidence is a clopen cylinder in the configuration space. -/
theorem isClopen_eval_eq (x y : ℂ) : IsClopen {ω : Ω k | ω x = ω y} :=
  (isClopen_discrete {p : Fin k × Fin k | p.1 = p.2}).preimage
    ((continuous_eval x).prodMk (continuous_eval y))

/-- For each fixed unit edge, almost surely the colors at its ends are distinct. -/
theorem ae_ne_of_norm_sub_eq_one (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y) {x y : ℂ} (hxy : ‖x - y‖ = 1) :
    ∀ᵐ ω ∂law c, ω x ≠ ω y := by
  let E : Set (Ω k) := {ω | ω x = ω y}
  have hE : IsClopen E := isClopen_eval_eq x y
  let F : C_c(Ω k, ℝ) :=
    ⟨⟨E.indicator (fun _ ↦ (1 : ℝ)), hE.continuous_indicator continuous_const⟩,
      HasCompactSupport.of_compactSpace _⟩
  have hF : functional c F = 0 := by
    apply functional_of_const_on_orbit
    intro r a
    have h : orbit c r a ∉ E := hc _ _ (by
      rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, hxy])
    exact Set.indicator_of_notMem h (fun _ : Ω k ↦ (1 : ℝ))
  have h0 : law c E ≤ ENNReal.ofReal (functional c F) :=
    RealRMK.rieszMeasure_le_of_eq_one _ (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      hE.isClosed.isCompact (fun _ hω ↦ Set.indicator_of_mem hω (fun _ : Ω k ↦ (1 : ℝ)))
  rw [hF, ENNReal.ofReal_zero] at h0
  simpa only [ae_iff, not_ne_iff] using nonpos_iff_eq_zero.mp h0

/-- In particular, almost surely the origin and any given unit vector have different colors. -/
theorem ae_ne_zero_of_norm_eq_one (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y) (z : ℂ) (hz : ‖z‖ = 1) :
    ∀ᵐ ω ∂law c, ω 0 ≠ ω z :=
  ae_ne_of_norm_sub_eq_one c hc (by simpa using hz)

/-- Every configuration in the (topological) support is proper. For a fixed edge,
the set of configurations separating its ends is closed and conull. -/
theorem proper_of_mem_support (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y) {ω : Ω k} (hω : ω ∈ (law c).support)
    (x y : ℂ) (hxy : ‖x - y‖ = 1) : ω x ≠ ω y :=
  Measure.support_subset_of_isClosed (isClopen_eval_eq (k := k) x y).compl.isClosed
    (ae_ne_of_norm_sub_eq_one c hc hxy) hω

/-- The Riesz law is regular, so its support has full measure. Consequently properness
holds at *all* edges on one conull set, without intersecting uncountably many conull sets. -/
theorem ae_proper (c : ℂ → Fin k) (hc : ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y) :
    ∀ᵐ ω ∂law c, ∀ x y : ℂ, ‖x - y‖ = 1 → ω x ≠ ω y :=
  Filter.Eventually.mono (Measure.support_mem_ae_of_regular (μ := law c))
    fun _ hω ↦ proper_of_mem_support c hc hω

end P2Analytic
