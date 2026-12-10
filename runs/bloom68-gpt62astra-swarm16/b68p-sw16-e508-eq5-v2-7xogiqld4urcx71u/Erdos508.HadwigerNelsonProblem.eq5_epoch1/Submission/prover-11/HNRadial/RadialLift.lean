import Mathlib
/-!
An induced real Hilbert representation for a local translation-invariant integration
functional on arbitrary bounded functions of bounded support. No measurability of the
vector fields is used. The coefficient calculation at the end uses perpendicular axes.
-/
noncomputable section
open UniformSpace Set MeasureTheory
open scoped InnerProductSpace
namespace HN508Lift

/-- Bounded functions with bounded support; separate bounds simplify all estimates. -/
def Good {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) : Prop :=
  (∃ B, ∀ t, ‖f t‖ ≤ B) ∧ (∃ R : ℝ, ∀ t, R < |t| → f t = 0)

namespace Good
variable {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E}
lemma zero : Good (fun _ : ℝ => (0 : E)) := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
lemma add (hf : Good f) (hg : Good g) : Good (fun t => f t + g t) := by
  obtain ⟨⟨B,hB⟩,R,hR⟩ := hf; obtain ⟨⟨C,hC⟩,S,hS⟩ := hg
  refine ⟨⟨B+C, fun t => (norm_add_le ..).trans (add_le_add (hB t) (hC t))⟩,
    max R S, fun t h => ?_⟩
  simp [hR t (lt_of_le_of_lt (le_max_left ..) h),hS t (lt_of_le_of_lt (le_max_right ..) h)]
lemma smul [NormedSpace ℝ E] (a : ℝ) (hf : Good f) : Good (fun t => a • f t) := by
  obtain ⟨⟨B,hB⟩,R,hR⟩ := hf
  refine ⟨⟨‖a‖ * B,fun t => ?_⟩,R,fun t h => by simp [hR t h]⟩
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
lemma shift (s : ℝ) (hf : Good f) : Good (fun t => f (t+s)) := by
  obtain ⟨⟨B,hB⟩,R,hR⟩ := hf
  refine ⟨⟨B,fun t => hB _⟩,R+|s|,fun t h => hR _ ?_⟩
  have hh := abs_sub (t+s) s
  rw [add_sub_cancel_right] at hh
  linarith
lemma inner [InnerProductSpace ℝ E] (hf : Good f) (hg : Good g) :
    Good (fun t => ⟪f t, g t⟫_ℝ) := by
  obtain ⟨⟨B,hB⟩,R,hR⟩ := hf; obtain ⟨⟨C,hC⟩,_,_⟩ := hg
  refine ⟨⟨B*C,fun t => (norm_inner_le_norm ..).trans
    (mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg (f t)).trans (hB t)))⟩,
    R,fun t h => by simp [hR t h]⟩
end Good

/-- The part of the local integration functional used in the induced representation. -/
structure LocInt where
  val : (ℝ → ℝ) → ℝ
  add : ∀ f g, Good f → Good g → val (fun t => f t + g t) = val f + val g
  mul : ∀ (a : ℝ) f, Good f → val (fun t => a * f t) = a * val f
  nonneg : ∀ f, Good f → (∀ t, 0 ≤ f t) → 0 ≤ val f
  shift : ∀ (s : ℝ) f, Good f → val (fun t => f (t+s)) = val f

section ShiftRep
variable (L : LocInt) (E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Space of possibly wild test vector fields, bundled as a real submodule. -/
def fields : Submodule ℝ (ℝ → E) where
  carrier := {f | Good f}
  zero_mem' := Good.zero
  add_mem' := Good.add
  smul_mem' := fun a _ hf => Good.smul a hf

/-- Type tag for the chosen local integral. -/
def Test (_L : LocInt) (E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] := ↥(fields E)
instance : AddCommGroup (Test L E) := inferInstanceAs (AddCommGroup ↥(fields E))
instance : Module ℝ (Test L E) := inferInstanceAs (Module ℝ ↥(fields E))

def Test.fn (x : Test L E) : ℝ → E := Subtype.val x
lemma Test.good (x : Test L E) : Good (x.fn L E) := Subtype.property x

private def ip (x y : Test L E) := L.val (fun t => ⟪x.fn L E t,y.fn L E t⟫_ℝ)
instance ipsCore : PreInnerProductSpace.Core ℝ (Test L E) where
  inner := ip L E
  conj_inner_symm x y := by
    simp only [RCLike.conj_to_real,ip]; congr 1; ext t; exact real_inner_comm _ _
  re_inner_nonneg x := L.nonneg _ ((x.good L E).inner (x.good L E)) fun t => real_inner_self_nonneg
  add_left x y z := by
    change L.val (fun t => ⟪x.fn L E t + y.fn L E t,z.fn L E t⟫_ℝ) = _
    simp only [inner_add_left]; exact L.add _ _ ((x.good L E).inner (z.good L E)) ((y.good L E).inner (z.good L E))
  smul_left x y r := by
    change L.val (fun t => ⟪r • x.fn L E t,y.fn L E t⟫_ℝ) = _
    simp only [real_inner_smul_left]; exact L.mul _ _ ((x.good L E).inner (y.good L E))
instance : SeminormedAddCommGroup (Test L E) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
instance : NormedSpace ℝ (Test L E) := InnerProductSpace.Core.toNormedSpace
instance : InnerProductSpace ℝ (Test L E) := InnerProductSpace.ofCore (ipsCore L E)

def shiftₗ (s : ℝ) : Test L E →ₗ[ℝ] Test L E where
  toFun x := ⟨fun t => x.fn L E (t+s),Good.shift s (x.good L E)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_ip (s : ℝ) (x y : Test L E) :
    ⟪shiftₗ L E s x, shiftₗ L E s y⟫_ℝ = ⟪x,y⟫_ℝ :=
  L.shift s _ ((x.good L E).inner (y.good L E))

def shiftIso (s : ℝ) : Test L E →ₗᵢ[ℝ] Test L E where
  toLinearMap := shiftₗ L E s
  norm_map' x := by
    have h := shift_ip L E s x x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

abbrev Space := Completion (Test L E)

def cm (s : ℝ) (x : Space L E) : Space L E := Completion.map (shiftIso L E s) x
@[simp] lemma cm_coe (s : ℝ) (x : Test L E) : cm L E s x = ↑(shiftIso L E s x) :=
  Completion.map_coe (shiftIso L E s).isometry.uniformContinuous x
@[fun_prop] lemma cm_cont (s : ℝ) : Continuous (cm L E s) := Completion.continuous_map

lemma cm_add (s : ℝ) (x y : Space L E) : cm L E s (x+y) = cm L E s x + cm L E s y := by
  refine Completion.induction_on₂ x y (isClosed_eq ((cm_cont L E s).comp continuous_add)
    (((cm_cont L E s).comp continuous_fst).add ((cm_cont L E s).comp continuous_snd))) ?_
  intro a b; rw [← Completion.coe_add,cm_coe,cm_coe,cm_coe,map_add,Completion.coe_add]
lemma cm_smul (s r : ℝ) (x : Space L E) : cm L E s (r • x) = r • cm L E s x := by
  refine Completion.induction_on x (isClosed_eq ((cm_cont L E s).comp (continuous_const_smul r))
    ((cm_cont L E s).const_smul r)) ?_
  intro a; rw [← Completion.coe_smul,cm_coe,cm_coe,map_smul,Completion.coe_smul]
lemma cm_norm (s : ℝ) (x : Space L E) : ‖cm L E s x‖ = ‖x‖ := by
  refine Completion.induction_on x (isClosed_eq (cm_cont L E s).norm continuous_norm) ?_
  intro a; simp
def actionₗ (s : ℝ) : Space L E →ₗᵢ[ℝ] Space L E where
  toFun := cm L E s
  map_add' := cm_add L E s
  map_smul' := cm_smul L E s
  norm_map' := cm_norm L E s
lemma actionₗ_zero (x : Space L E) : actionₗ L E 0 x = x := by
  refine Completion.induction_on x (isClosed_eq (actionₗ L E 0).continuous continuous_id) (fun y => ?_)
  change cm L E 0 y = (y : Space L E); rw [cm_coe]; congr 1
  apply Subtype.ext; funext t; exact congrArg (y.fn L E) (add_zero t)
lemma actionₗ_add (s t : ℝ) (x : Space L E) : actionₗ L E (s+t) x = actionₗ L E s (actionₗ L E t x) := by
  refine Completion.induction_on x (isClosed_eq (actionₗ L E (s+t)).continuous
    ((actionₗ L E s).continuous.comp (actionₗ L E t).continuous)) (fun y => ?_)
  change cm L E (s+t) y = cm L E s (cm L E t y)
  simp only [cm_coe]; congr 1; apply Subtype.ext; funext r
  exact congrArg (y.fn L E) (add_assoc r s t).symm

def action (s : ℝ) : Space L E ≃ₗᵢ[ℝ] Space L E := LinearIsometryEquiv.ofSurjective (actionₗ L E s) (by
  intro y; use actionₗ L E (-s) y; rw [← actionₗ_add, add_neg_cancel,actionₗ_zero])
@[simp] lemma action_zero (x : Space L E) : action L E 0 x = x := actionₗ_zero L E x
lemma action_add (s t : ℝ) (x : Space L E) : action L E (s+t) x = action L E s (action L E t x) := actionₗ_add L E s t x
@[simp] lemma coeff_test (x y : Test L E) (s : ℝ) :
    ⟪action L E s (x : Space L E),(y : Space L E)⟫_ℝ = L.val (fun t => ⟪x.fn L E (t+s),y.fn L E t⟫_ℝ) := by
  change ⟪cm L E s x,(y : Space L E)⟫_ℝ = _
  rw [cm_coe,Completion.inner_coe]; rfl
end ShiftRep

lemma Good.ofCompact {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) : Good f := by
  refine ⟨hs.exists_bound_of_continuous hc, ?_⟩
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs.isBounded
  refine ⟨R,fun t ht => ?_⟩
  by_contra h
  have hh := hR (subset_tsupport f (show t ∈ Function.support f from h))
  have : |t| ≤ R := by simpa [Real.dist_eq,Metric.mem_closedBall] using hh
  linarith

/-- The extension property on ordinary compactly supported continuous tests. -/
def Agrees (L : LocInt) := ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → L.val f = ∫ t, f t

private lemma axes_dist (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ -y) :
    ‖(Real.sqrt x : ℂ) - (Real.sqrt (-y) : ℂ) * Complex.I‖ = Real.sqrt (x-y) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Complex.sq_norm,Complex.normSq_apply,Real.sq_sqrt (by linarith : 0 ≤ x-y)]
  simp only [Complex.sub_re, Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
    sub_zero,Complex.sub_im,Complex.mul_I_im,zero_sub]
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy]

section Coeff
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : LocInt) (u : ℂ → E) (f : ℝ → ℝ)
variable (gram : ∀ x y, ⟪u x, u y⟫_ℝ = f ‖x-y‖)
include gram

private lemma gram_norm (z : ℂ) : ‖u z‖ = ‖u 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,gram,gram,sub_self,sub_self]

private lemma good_axis {p : ℝ → ℝ} (hp : Good p) (axis : ℝ → ℂ) :
    Good (fun t => p t • u (axis t)) := by
  obtain ⟨⟨B,hB⟩,R,hR⟩ := hp
  refine ⟨⟨B*‖u 0‖,fun t => ?_⟩,R,fun t h => by simp [hR t h]⟩
  rw [norm_smul,gram_norm u f gram]; gcongr; exact hB t

def fieldAxis (axis : ℝ → ℂ) (p : ℝ → ℝ) (hp : Good p) : Test L E :=
  ⟨fun t => p t • u (axis t),good_axis u f gram hp axis⟩

/-- Joint matrix-coefficient identity for perpendicular-axis fields. -/
theorem axes_coeff (p q : ℝ → ℝ) (hp : Continuous p) (hpK : HasCompactSupport p)
    (hq : Continuous q) (hqK : HasCompactSupport q)
    (hp0 : ∀ x ≤ 0, p x = 0) (hq0 : ∀ x ≥ 0, q x = 0) (hL : Agrees L) :
    ∃ A B : Space L E, ∀ s : ℝ, ⟪action L E s A,B⟫_ℝ =
        (∫ t : ℝ, p (t+s) * q t) * f (Real.sqrt s) := by
  have hpg := Good.ofCompact hp hpK; have hqg := Good.ofCompact hq hqK
  let A := fieldAxis L u f gram (fun t => (Real.sqrt t : ℂ)) p hpg
  let B := fieldAxis L u f gram (fun t => (Real.sqrt (-t) : ℂ) * Complex.I) q hqg
  refine ⟨A,B,fun s => ?_⟩
  rw [coeff_test]
  have hcs : HasCompactSupport (fun t => p (t+s) * q t) := HasCompactSupport.mul_left hqK
  have hct : Continuous (fun t => p (t+s) * q t) := by fun_prop
  have hpoint : (fun t => ⟪A.fn L E (t+s), B.fn L E t⟫_ℝ) =
      fun t => f (Real.sqrt s) * (p (t+s) * q t) := by
    funext t
    change ⟪p (t+s) • u _, q t • u _⟫_ℝ = _
    rw [real_inner_smul_left,real_inner_smul_right,gram]
    by_cases hx : t+s ≤ 0
    · simp [hp0 _ hx]
    by_cases hy : 0 ≤ t
    · simp [hq0 _ hy]
    rw [axes_dist _ _ (by linarith) (by linarith)]
    simp only [add_sub_cancel_left]; ring
  rw [hpoint,L.mul _ _ (Good.ofCompact hct hcs),hL _ hct hcs,mul_comm]

/-- The cutoff is one on any prescribed compact interval of positive squared radii, is
continuous on the entire line, and vanishes on nonpositive arguments. -/
theorem squared_radius_coeff (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) (hL : Agrees L) :
    ∃ (A B : Space L E) (φ : ℝ → ℝ), Continuous φ ∧ (∀ s ≤ 0, φ s = 0) ∧
      (∀ s ∈ Icc a b, φ s = 1) ∧ ∀ s : ℝ, ⟪action L E s A,B⟫_ℝ = φ s * f (Real.sqrt s) := by
  let p : ContDiffBump b := ⟨b-a/2,b-a/4,by linarith,by linarith⟩
  let k : ContDiffBump (-a/4) := ⟨a/8,a/4,by linarith,by linarith⟩
  let q := k.normed volume
  have p0 (x : ℝ) (hx : x ≤ 0) : p x = 0 := by
    apply p.zero_of_le_dist
    rw [Real.dist_eq,abs_of_nonpos (by linarith : x-b ≤ 0)]; change b-a/4 ≤ _; linarith
  have qs (t : ℝ) (ht : q t ≠ 0) : -a/2 < t ∧ t < 0 := by
    change t ∈ Function.support (k.normed volume) at ht
    rw [k.support_normed_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at ht
    change -(a/4) < t - -a/4 ∧ t - -a/4 < a/4 at ht; constructor <;> linarith
  have q0 (t : ℝ) (ht : 0 ≤ t) : q t = 0 := by by_contra hn; exact (qs t hn).2.not_ge ht
  obtain ⟨A,B,hAB⟩ := axes_coeff L u f gram p q p.continuous p.hasCompactSupport
    k.continuous_normed k.hasCompactSupport_normed p0 q0 hL
  refine ⟨A,B,_, ?_, ?_, ?_,hAB⟩
  · apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k := tsupport q) k.hasCompactSupport_normed
    · exact (((p.continuous.comp (continuous_snd.add continuous_fst)).mul
        (k.continuous_normed.comp continuous_snd))).continuousOn
    · intro s t _ ht; have hh : q t = 0 := by by_contra hn; exact ht (subset_tsupport _ hn)
      simp [hh]
  · intro s hs; apply integral_eq_zero_of_ae
    filter_upwards with t; by_cases h : 0 ≤ t
    · simp [q0 _ h]
    · simp [p0 _ (by linarith : t+s ≤ 0)]
  · intro s hs
    convert k.integral_normed (μ := volume) using 1
    apply integral_congr_ae
    filter_upwards with t; by_cases h : q t = 0
    · change p (t+s) * q t = q t; simp [h]
    · have hh := qs t h; have hx : p (t+s) = 1 := by
        apply p.one_of_mem_closedBall; rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
        change -(b-a/2) ≤ t+s-b ∧ t+s-b ≤ b-a/2
        rcases hs with ⟨hs₁,hs₂⟩; constructor <;> linarith
      simp only [hx,one_mul,q]
end Coeff
end HN508Lift
#print axioms HN508Lift.squared_radius_coeff
