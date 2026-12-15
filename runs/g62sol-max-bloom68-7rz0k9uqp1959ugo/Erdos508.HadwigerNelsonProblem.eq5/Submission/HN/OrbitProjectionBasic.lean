import Submission.HN.OrbitAverage

/-!
# Ordinary continuity and its orthogonal projections

A translation action by real linear isometries is allowed to be discrete. The
ordinary topology only enters the definition of a continuous vector. This file
also treats continuity along any additively parametrized subgroup.
-/

namespace HN.Orbit.Action

open Filter Topology
open scoped InnerProductSpace BigOperators

variable {A H B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
  [TopologicalSpace B] [TopologicalSpace C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Vectors whose orbit along the given additive parametrization is norm-continuous at zero.
Closedness uses the uniform isometry estimate, not continuity of the action. -/
def continuousAlong (ρ : Action A H) (φ : B →+ A) : ClosedSubmodule ℝ H where
  carrier := {v | Tendsto (fun t => ρ.T (φ t) v) (𝓝 0) (𝓝 v)}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using tendsto_const_nhds
  add_mem' := by
    intro v w hv hw
    simpa only [Set.mem_ofPred_eq, map_add] using Tendsto.add hv hw
  smul_mem' := by
    intro c v hv
    simpa only [Set.mem_ofPred_eq, map_smul] using Tendsto.const_smul hv c
  isClosed' := by
    apply isClosed_of_closure_subset
    intro v hv
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by positivity)
    have hw' := Metric.tendsto_nhds.mp hw (ε / 3) (by positivity)
    filter_upwards [hw'] with t ht
    have h := dist_triangle4 (ρ.T (φ t) v) (ρ.T (φ t) w) w v
    rw [(ρ.T (φ t)).isometry.dist_eq, dist_comm w v] at h
    linarith

variable (ρ : Action A H) (φ : B →+ A) (ψ : C →+ A)

@[simp] theorem mem_continuousAlong {v : H} :
    v ∈ ρ.continuousAlong φ ↔ Tendsto (fun t => ρ.T (φ t) v) (𝓝 0) (𝓝 v) := Iff.rfl

/-- Vectors continuous for the full ordinary translation topology. -/
abbrev continuousSubmodule [TopologicalSpace A] : ClosedSubmodule ℝ H :=
  ρ.continuousAlong (AddMonoidHom.id A)

/-- Continuity at zero of an orbit of a group action is equivalent to ordinary continuity. -/
theorem mem_continuousSubmodule_iff_continuous [TopologicalSpace A] [IsTopologicalAddGroup A]
    {v : H} : v ∈ ρ.continuousSubmodule ↔ Continuous (fun a => ρ.T a v) := by
  constructor
  · intro hv
    change Tendsto (fun a => ρ.T a v) (𝓝 0) (𝓝 v) at hv
    refine continuous_iff_continuousAt.mpr fun a => ?_
    have hzero : Tendsto (fun b : A => -a + b) (𝓝 a) (𝓝 0) :=
      neg_add_cancel a ▸ (continuous_const.add continuous_id).continuousAt
    refine Tendsto.congr' (Eventually.of_forall fun b => ?_)
      (((ρ.T a).continuous.tendsto v).comp (hv.comp hzero))
    change ρ.T a (ρ.T (-a + b) v) = ρ.T b v
    rw [← ρ.add_apply, ← add_assoc, add_neg_cancel, zero_add]
  · intro hv
    have h := hv.continuousAt (x := 0)
    change Tendsto (fun a => ρ.T a v) (𝓝 0) (𝓝 (ρ.T 0 v)) at h
    change Tendsto (fun a => ρ.T a v) (𝓝 0) (𝓝 v)
    simpa only [ρ.zero_apply] using h

/-- Full continuity implies continuity along a continuous additive parametrization. -/
theorem continuousSubmodule_le_continuousAlong [TopologicalSpace A] (hφ : Continuous φ) :
    ρ.continuousSubmodule ≤ ρ.continuousAlong φ := by
  intro v hv
  have hφ₀ : Tendsto φ (𝓝 0) (𝓝 0) := φ.map_zero ▸ hφ.continuousAt
  exact hv.comp hφ₀

/-- Reparametrization by an ordinary additive homeomorphism leaves the space unchanged. -/
theorem continuousAlong_comp_equiv (e : C ≃+ B) (he : Continuous e) (he' : Continuous e.symm) :
    ρ.continuousAlong (φ.comp e.toAddMonoidHom) = ρ.continuousAlong φ := by
  apply SetLike.ext
  intro v
  have he₀ : Tendsto e (𝓝 0) (𝓝 0) := e.map_zero ▸ he.continuousAt
  have he₀' : Tendsto e.symm (𝓝 0) (𝓝 0) := e.symm.map_zero ▸ he'.continuousAt
  constructor
  · intro hv
    rw [mem_continuousAlong] at hv ⊢
    simpa only [Function.comp_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      e.apply_symm_apply] using hv.comp he₀'
  · intro hv
    exact hv.comp he₀

/-- If two parametrizations have continuous splitting coordinates at zero, their continuity spaces
intersect in the full continuity space. For a field basis these are its two coordinate functions. -/
theorem continuousAlong_inf_eq [TopologicalSpace A] (hφ : Continuous φ) (hψ : Continuous ψ)
    (p : A → B) (q : A → C) (hp : Tendsto p (𝓝 0) (𝓝 0)) (hq : Tendsto q (𝓝 0) (𝓝 0))
    (hsum : ∀ a, φ (p a) + ψ (q a) = a) :
    (ρ.continuousAlong φ : Submodule ℝ H) ⊓ (ρ.continuousAlong ψ : Submodule ℝ H) =
      (ρ.continuousSubmodule : Submodule ℝ H) := by
  ext v
  constructor
  · rintro ⟨h₁, h₂⟩
    change Tendsto (fun a => ρ.T a v) (𝓝 0) (𝓝 v)
    have h₁' : Tendsto (fun a => ρ.T (φ (p a)) v) (𝓝 0) (𝓝 v) :=
      (ρ.mem_continuousAlong φ).mp h₁ |>.comp hp
    have h₂' : Tendsto (fun a => ρ.T (ψ (q a)) v) (𝓝 0) (𝓝 v) :=
      (ρ.mem_continuousAlong ψ).mp h₂ |>.comp hq
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp h₁' (ε / 2) (by positivity),
      Metric.tendsto_nhds.mp h₂' (ε / 2) (by positivity)] with a ha₁ ha₂
    have h := dist_triangle (ρ.T (φ (p a)) (ρ.T (ψ (q a)) v)) (ρ.T (φ (p a)) v) v
    rw [(ρ.T (φ (p a))).isometry.dist_eq, ← ρ.add_apply, hsum] at h
    linarith
  · intro hv
    exact ⟨ρ.continuousSubmodule_le_continuousAlong φ hφ hv,
      ρ.continuousSubmodule_le_continuousAlong ψ hψ hv⟩

/-- An isometric intertwiner transports the continuity space. -/
theorem mem_continuousAlong_transport (ψ : B →+ A) (U : H ≃ₗᵢ[ℝ] H)
    (hU : ∀ t x, U (ρ.T (φ t) x) = ρ.T (ψ t) (U x)) (x : H) :
    U x ∈ ρ.continuousAlong ψ ↔ x ∈ ρ.continuousAlong φ := by
  simp only [mem_continuousAlong]
  constructor
  · intro hx
    have h : Tendsto (fun t => U.symm (ρ.T (ψ t) (U x))) (𝓝 0) (𝓝 x) := by
      simpa only [Function.comp_def, U.symm_apply_apply] using
        ((U.symm.continuous.tendsto (U x)).comp hx)
    refine Tendsto.congr' (Eventually.of_forall fun t => ?_) h
    exact (congrArg U.symm (hU t x)).symm.trans (U.symm_apply_apply _)
  · intro hx
    exact Tendsto.congr' (Eventually.of_forall fun t => hU t x) ((U.continuous.tendsto x).comp hx)

variable [CompleteSpace H]

/-- The orthogonal projection along an additive parametrization, as an operator on the space. -/
noncomputable abbrev projectionAlong : H →L[ℝ] H :=
  (ρ.continuousAlong φ : Submodule ℝ H).starProjection

/-- Orthogonal projection onto the vectors with an ordinary norm-continuous translation orbit. -/
noncomputable abbrev continuousProjection [TopologicalSpace A] : H →L[ℝ] H :=
  ρ.projectionAlong (AddMonoidHom.id A)

/-- The part of a vector orthogonal to the continuous space. -/
noncomputable def residual [TopologicalSpace A] (v : H) : H := v - ρ.continuousProjection v

theorem residual_mem_orthogonal [TopologicalSpace A] (v : H) :
    ρ.residual v ∈ (ρ.continuousSubmodule : Submodule ℝ H)ᗮ :=
  (ρ.continuousSubmodule : Submodule ℝ H).sub_starProjection_mem_orthogonal v

@[simp] theorem continuousProjection_residual [TopologicalSpace A] (v : H) :
    ρ.continuousProjection (ρ.residual v) = 0 :=
  ((ρ.continuousSubmodule : Submodule ℝ H).starProjection_apply_eq_zero_iff).mpr
    (ρ.residual_mem_orthogonal v)

theorem projectionAlong_eq_zero_iff {x : H} :
    ρ.projectionAlong φ x = 0 ↔ ∀ y ∈ ρ.continuousAlong φ, ⟪y, x⟫_ℝ = 0 :=
  (ρ.continuousAlong φ : Submodule ℝ H).starProjection_apply_eq_zero_iff

/-- An isometric intertwiner also transports the orthogonal projections. -/
theorem projectionAlong_transport (ψ : B →+ A) (U : H ≃ₗᵢ[ℝ] H)
    (hU : ∀ t x, U (ρ.T (φ t) x) = ρ.T (ψ t) (U x)) (x : H) :
    ρ.projectionAlong ψ (U x) = U (ρ.projectionAlong φ x) := by
  let K := (ρ.continuousAlong φ : Submodule ℝ H)
  let L := (ρ.continuousAlong ψ : Submodule ℝ H)
  apply L.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (ρ.mem_continuousAlong_transport φ ψ U hU _).mpr (K.starProjection_apply_mem x)
  · intro y hy
    obtain ⟨z, rfl⟩ := U.surjective y
    have hz := (ρ.mem_continuousAlong_transport φ ψ U hU z).mp hy
    rw [← U.map_sub, U.inner_map_map]
    exact K.starProjection_inner_eq_zero x z hz

/-- The full projection intertwines every isometric implementation of a continuous additive
change of variables with continuous inverse. -/
theorem continuousProjection_transport [TopologicalSpace A] (e : A ≃+ A)
    (he : Continuous e) (he' : Continuous e.symm) (U : H ≃ₗᵢ[ℝ] H)
    (hU : ∀ a x, U (ρ.T a x) = ρ.T (e a) (U x)) (x : H) :
    ρ.continuousProjection (U x) = U (ρ.continuousProjection x) := by
  have h := ρ.projectionAlong_transport (AddMonoidHom.id A)
    ((AddMonoidHom.id A).comp e.toAddMonoidHom) U hU x
  simpa only [projectionAlong, continuousProjection,
    ρ.continuousAlong_comp_equiv (AddMonoidHom.id A) e he he'] using h

/-- The residual of a fixed vector is fixed by the same isometry. -/
theorem residual_transport [TopologicalSpace A] (e : A ≃+ A)
    (he : Continuous e) (he' : Continuous e.symm) (U : H ≃ₗᵢ[ℝ] H)
    (hU : ∀ a x, U (ρ.T a x) = ρ.T (e a) (U x)) (x : H) :
    U (ρ.residual x) = ρ.residual (U x) := by
  rw [residual, residual, map_sub, ρ.continuousProjection_transport e he he' U hU]

section Commutative

variable {D : Type*} [AddCommGroup D] (σ : Action D H) (f : B →+ D) (g : C →+ D)

/-- Each continuity space reduces translations; its orthogonal projection commutes with them. -/
theorem projectionAlong_translate (a : D) (x : H) :
    σ.projectionAlong f (σ.T a x) = σ.T a (σ.projectionAlong f x) :=
  σ.projectionAlong_transport f f (σ.T a) (fun t y => by
    rw [← σ.add_apply, ← σ.add_apply, add_comm a (f t)]) x

/-- In particular the full ordinary-continuity projection commutes with translations. -/
theorem continuousProjection_translate [TopologicalSpace D] (a : D) (x : H) :
    σ.continuousProjection (σ.T a x) = σ.T a (σ.continuousProjection x) :=
  σ.projectionAlong_translate (AddMonoidHom.id D) a x

/-- Translation commutation and continuity of the projection preserve other continuity spaces. -/
theorem projectionAlong_preserves {x : H} (hx : x ∈ σ.continuousAlong g) :
    σ.projectionAlong f x ∈ σ.continuousAlong g := by
  rw [mem_continuousAlong] at hx ⊢
  exact Tendsto.congr' (Eventually.of_forall fun t => σ.projectionAlong_translate f (g t) x)
    (((σ.projectionAlong f).continuous.tendsto x).comp hx)

/-- Orthogonal projections onto any two such continuity spaces commute. -/
theorem projectionAlong_commute :
    (σ.projectionAlong f).comp (σ.projectionAlong g) =
      (σ.projectionAlong g).comp (σ.projectionAlong f) := by
  ext x
  let K := (σ.continuousAlong f : Submodule ℝ H)
  let L := (σ.continuousAlong g : Submodule ℝ H)
  change K.starProjection (L.starProjection x) = L.starProjection (K.starProjection x)
  symm
  apply L.eq_starProjection_of_mem_of_inner_eq_zero
  · exact σ.projectionAlong_preserves f g (L.starProjection_apply_mem x)
  · intro y hy
    rw [← map_sub, K.inner_starProjection_left_eq_right]
    exact L.starProjection_inner_eq_zero x _ (σ.projectionAlong_preserves f g hy)

/-- If the two spaces intersect in the full continuity space, their product is the full projection. -/
theorem projectionAlong_comp_eq [TopologicalSpace D]
    (h : (σ.continuousAlong f : Submodule ℝ H) ⊓ (σ.continuousAlong g : Submodule ℝ H) =
      (σ.continuousSubmodule : Submodule ℝ H)) :
    (σ.projectionAlong f).comp (σ.projectionAlong g) = σ.continuousProjection := by
  ext x
  let K := (σ.continuousAlong f : Submodule ℝ H)
  let L := (σ.continuousAlong g : Submodule ℝ H)
  let F := (σ.continuousSubmodule : Submodule ℝ H)
  change K.starProjection (L.starProjection x) = F.starProjection x
  symm
  apply F.eq_starProjection_of_mem_of_inner_eq_zero
  · change K.starProjection (L.starProjection x) ∈ (σ.continuousSubmodule : Submodule ℝ H)
    rw [← h]
    exact ⟨K.starProjection_apply_mem _,
      σ.projectionAlong_preserves f g (L.starProjection_apply_mem _)⟩
  · intro y hy
    change y ∈ (σ.continuousSubmodule : Submodule ℝ H) at hy
    rw [← h] at hy
    rw [← sub_add_sub_cancel x (L.starProjection x) (K.starProjection (L.starProjection x)),
      inner_add_left, L.starProjection_inner_eq_zero x y hy.2,
      K.starProjection_inner_eq_zero _ y hy.1, add_zero]

end Commutative

/-- The two projections of a full residual are orthogonal when their product is the full projection. -/
theorem inner_projectionAlong_eq_zero_of_comp [TopologicalSpace A] {w : H}
    (hw : ρ.continuousProjection w = 0)
    (hcomp : (ρ.projectionAlong φ).comp (ρ.projectionAlong ψ) = ρ.continuousProjection) :
    ⟪ρ.projectionAlong φ w, ρ.projectionAlong ψ w⟫_ℝ = 0 := by
  change ⟪(ρ.continuousAlong φ : Submodule ℝ H).starProjection w, ρ.projectionAlong ψ w⟫_ℝ = 0
  rw [Submodule.inner_starProjection_left_eq_right]
  have h := DFunLike.congr_fun hcomp w
  exact (congrArg (inner ℝ w) (h.trans hw)).trans (inner_zero_right _)

/-- Finite norm bound for projections of a full residual onto pairwise transverse spaces.
The proof is Pythagoras applied to the sum of the mutually orthogonal projections. -/
theorem sum_norm_projectionAlong_sq_le [TopologicalSpace A] {ι : Type*} (s : Finset ι)
    (line : ι → B →+ A) {w : H} (hw : ρ.continuousProjection w = 0)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (ρ.projectionAlong (line i)).comp (ρ.projectionAlong (line j)) = ρ.continuousProjection) :
    ∑ i ∈ s, ‖ρ.projectionAlong (line i) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  classical
  let v (i : ι) := ρ.projectionAlong (line i) w
  let u := ∑ i ∈ s, v i
  have horth (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (hij : i ≠ j) :
      ⟪v i, v j⟫_ℝ = 0 :=
    ρ.inner_projectionAlong_eq_zero_of_comp (line i) (line j) hw (hpair i hi j hj hij)
  have hnorm : ‖u‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
    simp only [u, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_eq_single_of_mem i hi (fun j hj hji => horth j hj i hi hji)
  have hinner : ⟪u, w⟫_ℝ = ∑ i ∈ s, ‖v i‖ ^ 2 := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    let K := (ρ.continuousAlong (line i) : Submodule ℝ H)
    change ⟪K.starProjection w, w⟫_ℝ = ‖K.starProjection w‖ ^ 2
    have hp := K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem w)
    calc
      _ = ⟪w, K.starProjection w⟫_ℝ := K.inner_starProjection_left_eq_right w w
      _ = ⟪K.starProjection w, K.starProjection w⟫_ℝ := by
        simpa only [hp] using (K.inner_starProjection_left_eq_right w (K.starProjection w)).symm
      _ = _ := real_inner_self_eq_norm_sq _
  have h := sq_nonneg ‖w - u‖
  rw [norm_sub_sq_real, real_inner_comm u w, hinner, hnorm] at h
  linarith

/-- A projection of a full residual vanishes if infinitely many pairwise transverse lines
have the same projection norm. Only finite sums are used, with no separability hypothesis. -/
theorem projectionAlong_eq_zero_of_same_norm [TopologicalSpace A] {w : H}
    (hw : ρ.continuousProjection w = 0) (line : ℕ → B →+ A)
    (hpair : Pairwise fun i j =>
      (ρ.projectionAlong (line i)).comp (ρ.projectionAlong (line j)) = ρ.continuousProjection)
    (hnorm : ∀ i, ‖ρ.projectionAlong φ w‖ = ‖ρ.projectionAlong (line i) w‖) :
    ρ.projectionAlong φ w = 0 := by
  by_contra h
  let r := ‖ρ.projectionAlong φ w‖ ^ 2
  have hr : 0 < r := pow_pos (norm_pos_iff.mpr h) _
  obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ ^ 2 / r)
  have hbound : (N : ℝ) * r ≤ ‖w‖ ^ 2 := calc
    _ = ∑ i ∈ Finset.range N, r := by simp [nsmul_eq_mul]
    _ = ∑ i ∈ Finset.range N, ‖ρ.projectionAlong (line i) w‖ ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (hnorm i)
    _ ≤ _ := ρ.sum_norm_projectionAlong_sq_le (Finset.range N) line hw
      (fun _ _ _ _ hij => hpair hij)
  exact (not_lt_of_ge hbound) ((div_lt_iff₀ hr).mp hN)

end HN.Orbit.Action
