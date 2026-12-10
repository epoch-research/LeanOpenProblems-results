import Submission.Replica17.Radial.Radial1API

/-! # Mean-square representation of bounded compactly supported sections -/

noncomputable section
namespace Radial6
section Interface

def Nice {H : Type*} [SeminormedAddCommGroup H] (f : ℝ → H) : Prop :=
  HasCompactSupport f ∧ ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C

structure Mean where
  app : (ℝ → ℝ) → ℝ
  add {f g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) :
    app (fun t ↦ f t + g t) = app f + app g
  smul (c : ℝ) {f : ℝ → ℝ} (hf : Nice f) :
    app (fun t ↦ c * f t) = c * app f
  pos {f : ℝ → ℝ} (hf : Nice f) (h0 : ∀ t, 0 ≤ f t) : 0 ≤ app f
  translate (s : ℝ) {f : ℝ → ℝ} (hf : Nice f) :
    app (fun t ↦ f (t + s)) = app f

variable {H : Type*} [SeminormedAddCommGroup H] {f g : ℝ → H}

theorem Nice.shift (hf : Nice f) (s : ℝ) : Nice (fun t ↦ f (t + s)) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.comp_homeomorph (Homeomorph.addRight s), C, fun t ↦ hC (t + s)⟩

theorem Nice.sub (hf : Nice f) (hg : Nice g) : Nice (fun t ↦ f t - g t) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hC t) (hD t))⟩

theorem Nice.nsq (hf : Nice f) : Nice (fun t ↦ ‖f t‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨hf.1.comp_left (g := fun x : H ↦ ‖x‖ ^ 2) (by simp), C ^ 2, fun t ↦ ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC t) 2

theorem Mean.mono (M : Mean) {u v : ℝ → ℝ} (hu : Nice u) (hv : Nice v)
    (h : ∀ t, u t ≤ v t) : M.app u ≤ M.app v := by
  have hp := M.pos (hv.sub hu) (fun t ↦ sub_nonneg.mpr (h t))
  calc M.app u ≤ M.app (fun t ↦ v t - u t) + M.app u := le_add_of_nonneg_left hp
       _ = M.app v := by simpa only [sub_add_cancel] using (M.add (hv.sub hu) hu).symm

end Interface

open Filter Metric Set
open scoped Topology

/-- The mean squared norm of the translation difference tends to zero for
continuous compactly supported sections. No measurability is needed. -/
theorem continuousSq (M : Mean) {H : Type*} [NormedAddCommGroup H]
    (f : ℝ → H) (hc : Continuous f) (hf : Nice f) :
    Tendsto (fun s : ℝ ↦ M.app (fun t ↦ ‖f (t + s) - f t‖ ^ 2)) (𝓝 0) (𝓝 0) := by
  classical
  -- Every difference with ‖s‖ ≤ 1 vanishes outside this one compact set.
  let K := cthickening 1 (tsupport f)
  let χ : ℝ → ℝ := K.indicator (fun _ ↦ 1)
  have hK : IsCompact K := hf.1.isCompact.cthickening
  have hweight (a : ℝ) : Nice (fun t ↦ a * χ t) := by
    refine ⟨HasCompactSupport.intro hK (fun t ht ↦ ?_), ‖a‖, fun t ↦ ?_⟩
    · simp [χ, ht]
    · by_cases ht : t ∈ K <;> simp [χ, ht]
  have hχ : Nice χ := by simpa only [one_mul] using hweight 1
  apply Metric.tendsto_nhds_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, haε⟩ := exists_pos_mul_lt hε (M.app χ)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hf.1.uniformContinuous_of_continuous hc) (Real.sqrt a) (Real.sqrt_pos.2 ha)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {s} hs ↦ ?_⟩
  rw [dist_zero_right, lt_min_iff] at hs
  have hsq : Nice (fun t ↦ ‖f (t + s) - f t‖ ^ 2) := ((hf.shift s).sub hf).nsq
  have hnonneg := M.pos hsq (fun t ↦ sq_nonneg _)
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnonneg]
  calc
    M.app (fun t ↦ ‖f (t + s) - f t‖ ^ 2) ≤ M.app (fun t ↦ a * χ t) := by
      apply M.mono hsq (hweight a)
      intro t
      by_cases ht : t ∈ K
      · simp only [χ, indicator_of_mem ht, mul_one]
        have hd : dist (t + s) t < δ := by simpa only [dist_self_add_left] using hs.1
        have hlt : ‖f (t + s) - f t‖ < Real.sqrt a := by
          simpa only [dist_eq_norm] using hclose hd
        exact ((Real.lt_sqrt (norm_nonneg _)).mp hlt).le
      · have h0 : f t = 0 := image_eq_zero_of_notMem_tsupport
          (fun h ↦ ht (self_subset_cthickening _ h))
        have h1 : f (t + s) = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦
          ht (mem_cthickening_of_dist_le t (t + s) 1 (tsupport f) h
            (by simpa only [dist_self_add_right] using hs.2.le)))
        simp [χ, ht, h0, h1]
    _ = a * M.app χ := M.smul a hχ
    _ < ε := by simpa only [mul_comm] using haε


section Functions
variable {H : Type*} [SeminormedAddCommGroup H]

theorem Nice.zero : Nice (fun _ : ℝ => (0 : H)) := by
  exact ⟨HasCompactSupport.zero, 0, by simp⟩

theorem Nice.add {f g : ℝ → H} (hf : Nice f) (hg : Nice g) : Nice (fun t => f t + g t) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun t => (norm_add_le _ _).trans (add_le_add (hC t) (hD t))⟩

theorem Nice.const_smul [NormedSpace ℝ H] {f : ℝ → H} (hf : Nice f) (r : ℝ) :
    Nice (fun t => r • f t) := by
  obtain ⟨C,hC⟩ := hf.2
  exact ⟨hf.1.comp_left (g := fun x : H => r • x) (smul_zero r), ‖r‖ * C, fun t => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)⟩

theorem Nice.inner [InnerProductSpace ℝ H] {f g : ℝ → H} (hf : Nice f) (hg : Nice g) :
    Nice (fun t => inner ℝ (f t) (g t)) := by
  obtain ⟨C,hC⟩ := hf.2
  obtain ⟨D,hD⟩ := hg.2
  refine ⟨HasCompactSupport.intro hf.1.isCompact (fun x hx => ?_), C*D, fun t => ?_⟩
  · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC _) (hD _) (norm_nonneg _)
      ((norm_nonneg (f _)).trans (hC t)))
theorem Nice.of_cont {f : ℝ → H} (hc : Continuous f) (hs : HasCompactSupport f) : Nice f :=
  ⟨hs, hs.exists_bound_of_continuous hc⟩

theorem Nice.weight [NormedSpace ℝ H] {φ : ℝ → ℝ} (hφ : Nice φ) {g : ℝ → H}
    {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) : Nice (fun t => φ t • g t) := by
  obtain ⟨D,hD⟩ := hφ.2
  exact ⟨hφ.1.smul_right, D*C, fun t => (norm_smul _ _).le.trans
    (mul_le_mul (hD _) (hg _) (norm_nonneg _) ((norm_nonneg (φ t)).trans (hD t)))⟩

theorem Nice.bounds {g : ℝ → ℝ} (hg : Nice g) : ∃ R M : ℝ,
    0 ≤ R ∧ 0 ≤ M ∧ (∀x, |g x| ≤ M) ∧ ∀x, R < |x| → g x = 0 := by
  obtain ⟨R,hR,hsub⟩ := hg.1.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨C,hC⟩ := hg.2
  refine ⟨R,C,hR.le,(norm_nonneg (g 0)).trans (hC _),hC,fun x hx => ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun h =>
    hx.not_ge (by simpa [Metric.mem_closedBall, Real.dist_eq] using hsub h))
end Functions

section Pre
variable (M : Mean) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def niceSub : Submodule ℝ (ℝ → H) where
  carrier := {f | Nice f}
  zero_mem' := Nice.zero
  add_mem' := Nice.add
  smul_mem' r _ hf := hf.const_smul r

/-- Raw (non-separated) space of sections. Its Hilbert seminorm depends on the mean. -/
@[nolint unusedArguments] def Pre (_M : Mean) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] := ↥(niceSub E)

instance : AddCommGroup (Pre M H) := inferInstanceAs (AddCommGroup ↥(niceSub H))
instance : Module ℝ (Pre M H) := inferInstanceAs (Module ℝ ↥(niceSub H))

private abbrev val (f : Pre M H) : ℝ → H := (f : ↥(niceSub H)).val

private theorem val_nice (f : Pre M H) : Nice (val M H f) := (f : ↥(niceSub H)).property

instance instPreCore : PreInnerProductSpace.Core ℝ (Pre M H) where
  inner f g := M.app (fun x => inner ℝ (val M H f x) (val M H g x))
  conj_inner_symm f g := by simp only [RCLike.conj_to_real]; congr 1; ext t; exact real_inner_comm _ _
  re_inner_nonneg f := M.pos ((val_nice M H f).inner (val_nice M H f)) (fun _ => real_inner_self_nonneg)
  add_left f g h := by
    change M.app (fun x => inner ℝ (val M H f x + val M H g x) (val M H h x)) = _
    simp only [inner_add_left]; exact M.add ((val_nice M H f).inner (val_nice M H h))
        ((val_nice M H g).inner (val_nice M H h))
  smul_left f g r := by
    change M.app (fun x => inner ℝ (r • val M H f x) (val M H g x)) = r * _
    simp only [real_inner_smul_left]; exact M.smul r ((val_nice M H f).inner (val_nice M H g))

instance : SeminormedAddCommGroup (Pre M H) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
instance : InnerProductSpace ℝ (Pre M H) := InnerProductSpace.ofCore _

abbrev Space := UniformSpace.Completion (Pre M H)

private def preTranslate (s : ℝ) : Pre M H →ₗᵢ[ℝ] Pre M H where
  toFun f := (⟨_, (val_nice M H f).shift s⟩ : ↥(niceSub H))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact M.translate s ((val_nice M H f).inner (val_nice M H f))

private def op (s : ℝ) : Space M H →ₗᵢ[ℝ] Space M H where
  toFun := UniformSpace.Completion.map (preTranslate M H s)
  map_add' x y := by
    have hh : Continuous (UniformSpace.Completion.map (preTranslate M H s)) := UniformSpace.Completion.continuous_map
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (hh.comp continuous_add)
        ((hh.comp continuous_fst).add
        (hh.comp continuous_snd))) ?_
    intro a b
    simp only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.map_coe
      (preTranslate M H s).isometry.uniformContinuous, map_add]
  map_smul' r x := by
    have hh : Continuous (UniformSpace.Completion.map (preTranslate M H s)) := UniformSpace.Completion.continuous_map
    change UniformSpace.Completion.map (preTranslate M H s) (r • x) = r • _
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (hh.comp (continuous_const_smul r))
        (hh.const_smul r)) ?_
    intro a
    simp only [← UniformSpace.Completion.coe_smul,
      UniformSpace.Completion.map_coe (preTranslate M H s).isometry.uniformContinuous, map_smul]
  norm_map' x := by
    change ‖UniformSpace.Completion.map (preTranslate M H s) x‖ = ‖x‖
    refine UniformSpace.Completion.induction_on x (isClosed_eq
      UniformSpace.Completion.continuous_map.norm continuous_norm) ?_
    intro a
    simp only [UniformSpace.Completion.map_coe (preTranslate M H s).isometry.uniformContinuous,
      UniformSpace.Completion.norm_coe, LinearIsometry.norm_map]

private theorem op_coe (s : ℝ) (x : Pre M H) : op M H s x = (preTranslate M H s x : Space M H) :=
  UniformSpace.Completion.map_coe (preTranslate M H s).isometry.uniformContinuous x

def rep : Radial1.Rep ℝ (Space M H) where
  op := op M H
  zero_op x := by
    refine UniformSpace.Completion.induction_on x (isClosed_eq (op M H 0).continuous continuous_id) ?_
    intro a
    rw [op_coe]
    congr 1
    apply Subtype.ext
    ext t
    change val M H a (t + 0) = _; rw [add_zero]
  add_op s t x := by
    refine UniformSpace.Completion.induction_on x (isClosed_eq (op M H _).continuous
      ((op M H s).continuous.comp (op M H t).continuous)) ?_
    intro a
    rw [op_coe, op_coe, op_coe]
    congr 1
    apply Subtype.ext
    ext j
    change val M H a (j + (s + t)) = val M H a ((j+s)+t)
    rw [add_assoc]

variable {H}
def lift (f : ℝ → H) (hf : Nice f) : Space M H := UniformSpace.Completion.coe' (α := Pre M H) ⟨f,hf⟩

@[simp] theorem inner_lift_lift {f g : ℝ → H} (hf : Nice f) (hg : Nice g) :
    inner ℝ (lift M f hf) (lift M g hg) = M.app (fun t => inner ℝ (f t) (g t)) :=
  UniformSpace.Completion.inner_coe _ _

theorem op_lift {f : ℝ → H} (hf : Nice f) (s : ℝ) :
    (rep M H).op s (lift M f hf) = lift M (fun t => f (t+s)) (hf.shift s) := op_coe M H s _

theorem lift_sub {f g : ℝ → H} (hf : Nice f) (hg : Nice g) :
    lift M (fun t => f t - g t) (hf.sub hg) = lift M f hf - lift M g hg :=
  UniformSpace.Completion.coe_sub (α := Pre M H) ⟨f,hf⟩ ⟨g,hg⟩

theorem continuous_op_lift {f : ℝ → H} (hc : Continuous f) (hf : Nice f) :
    Continuous (fun s => (rep M H).op s (lift M f hf)) := by
  have hd (s : ℝ) : dist ((rep M H).op s (lift M f hf)) (lift M f hf) =
      Real.sqrt (M.app (fun t => ‖f (t+s) - f t‖^2)) := by
    rw [op_lift, dist_eq_norm, ← lift_sub, ← Real.sqrt_sq (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, inner_lift_lift]
    simp only [real_inner_self_eq_norm_sq]
  have h0 : Tendsto (fun s => (rep M H).op s (lift M f hf)) (𝓝 0) (𝓝 (lift M f hf)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [hd]
    simpa only [Real.sqrt_zero] using (continuousSq M f hc hf).sqrt
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hl : Tendsto (fun t : ℝ => t-s) (𝓝 s) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id.sub_const s : Tendsto _ (𝓝 s) _)
  change Tendsto _ (𝓝 s) (𝓝 ((rep M H).op s (lift M f hf)))
  have hr := ((rep M H).op s).continuous.continuousAt.tendsto.comp (h0.comp hl)
  simpa only [Function.comp_def, ← (rep M H).add_op, add_sub_cancel] using hr

theorem coeff {f g : ℝ → H} (hf : Nice f) (hg : Nice g) (s : ℝ) :
    inner ℝ ((rep M H).op s (lift M f hf)) (lift M g hg) =
      M.app (fun t => inner ℝ (f (t+s)) (g t)) := by rw [op_lift, inner_lift_lift]

end Pre
end Radial6
end
