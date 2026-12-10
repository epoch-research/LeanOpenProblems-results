import Submission.Radial.Basic

/-!
# Continuous and singular projections for isometric actions

`Action.cSpace` is closed because convergence of the vector gives *uniform* convergence
of its orbit map. No continuity of the representation in the group parameter is used.
- The orthogonal projections `Action.cProj`, `Action.sProj` are ambient-space operators.
- `Action.cProj_intertwine` allows a homeomorphic change of the group parameter.
- `Action.cProj_comm_of_symmetric` applies, in particular, to a commuting line projection.
-/

namespace Erdos508.Radial

noncomputable section

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Action

section Projection

variable {G : Type*} [AddGroup G] [TopologicalSpace G] (T : Action G H)

/-- The closed subspace of vectors with continuous orbit map. -/
def cSpace : ClosedSubmodule ℝ H where
  carrier := {v | IsCVec T v}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, IsCVec, map_zero] using
    (continuous_const : Continuous (fun _ : G => (0 : H)))
  add_mem' := by
    intro v w hv hw
    simpa only [Set.mem_ofPred_eq, IsCVec, map_add] using (show Continuous (fun x => T.op x v + T.op x w) from
      Continuous.add hv hw)
  smul_mem' := by
    intro r v hv
    simpa only [Set.mem_ofPred_eq, IsCVec, map_smul] using (show Continuous (fun x => r • T.op x v) from
      continuous_const.smul hv)
  isClosed' := by
    apply IsSeqClosed.isClosed
    intro f v hf hv
    have hu : TendstoUniformly (fun n x => T.op x (f n)) (fun x => T.op x v) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
      intro x
      simpa only [(T.op x).dist_map, dist_comm v] using hn
    exact hu.continuous (Eventually.of_forall hf).frequently

@[simp] theorem mem_cSpace {v : H} : v ∈ T.cSpace ↔ IsCVec T v := Iff.rfl

theorem mem_cSpace_orthogonal {v : H} : v ∈ T.cSpace.toSubmoduleᗮ ↔ IsSVec T v :=
  T.cSpace.toSubmodule.mem_orthogonal' v

variable [CompleteSpace H]

/-- Orthogonal projection onto the continuous vectors. -/
def cProj : H →L[ℝ] H := T.cSpace.toSubmodule.starProjection

/-- Complementary projection onto the singular vectors. -/
def sProj : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - T.cProj

theorem sProj_apply (v : H) : T.sProj v = v - T.cProj v := rfl

theorem cProj_add_sProj (v : H) : T.cProj v + T.sProj v = v := by
  rw [sProj_apply, add_sub_cancel]

theorem isCVec_cProj (v : H) : IsCVec T (T.cProj v) :=
  T.cSpace.toSubmodule.starProjection_apply_mem v

theorem isSVec_sProj (v : H) : IsSVec T (T.sProj v) :=
  fun w hw => Submodule.starProjection_inner_eq_zero (K := T.cSpace.toSubmodule) v w hw

/-- Canonical continuous plus singular decomposition, also in existential form. -/
theorem exists_cVec_sVec (v : H) : ∃ c s, IsCVec T c ∧ IsSVec T s ∧ v = c + s :=
  ⟨_, _, T.isCVec_cProj v, T.isSVec_sProj v, (T.cProj_add_sProj v).symm⟩

theorem cProj_eq_of_decomp {v c : H} (hc : IsCVec T c) (hs : IsSVec T (v - c)) :
    T.cProj v = c := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hc hs

theorem cProj_eq_zero_iff (v : H) : T.cProj v = 0 ↔ IsSVec T v :=
  (T.cSpace.toSubmodule.starProjection_apply_eq_zero_iff).trans T.mem_cSpace_orthogonal

theorem cProj_eq_self_iff (v : H) : T.cProj v = v ↔ IsCVec T v :=
  Submodule.starProjection_eq_self_iff

theorem cProj_inner (v w : H) : inner ℝ (T.cProj v) w = inner ℝ v (T.cProj w) :=
  T.cSpace.toSubmodule.inner_starProjection_left_eq_right v w

theorem inner_cProj_eq_norm_sq (v : H) : inner ℝ (T.cProj v) v = ‖T.cProj v‖ ^ 2 :=
  T.cSpace.toSubmodule.re_inner_starProjection_eq_normSq v

variable {G' : Type*} [AddGroup G'] [TopologicalSpace G'] (S : Action G' H)

omit [CompleteSpace H] in
/-- Transport of continuous vectors by an isometric intertwiner, up to a homeomorphic
reparametrization of translations. In particular, no group law on intertwiners is needed. -/
theorem isCVec_intertwine_iff (A : H ≃ₗᵢ[ℝ] H) (e : G ≃ₜ G')
    (hA : ∀ x v, A (T.op x v) = S.op (e x) (A v)) (v : H) :
    IsCVec S (A v) ↔ IsCVec T v := calc
  Continuous (fun x => S.op x (A v)) ↔ Continuous ((fun x => S.op x (A v)) ∘ e) :=
    e.comp_continuous_iff'.symm
  _ ↔ Continuous (A ∘ (fun x => T.op x v)) := by simp only [Function.comp_def, hA]
  _ ↔ _ := A.isometry.comp_continuous_iff

/-- Orthogonal projection intertwines the same isometries as the continuous subspace. -/
theorem cProj_intertwine (A : H ≃ₗᵢ[ℝ] H) (e : G ≃ₜ G')
    (hA : ∀ x v, A (T.op x v) = S.op (e x) (A v)) (v : H) :
    S.cProj (A v) = A (T.cProj v) := by
  have hcv := T.isCVec_intertwine_iff S A e hA
  apply S.cProj_eq_of_decomp ((hcv _).mpr (T.isCVec_cProj v))
  intro w hw
  obtain ⟨w, rfl⟩ := A.surjective w
  rw [← map_sub, A.inner_map_map]
  exact T.isSVec_sProj v w ((hcv w).mp hw)

omit [CompleteSpace H] in
/-- Every continuous linear operator in the commutant preserves continuous vectors. -/
theorem isCVec_of_comm (A : H →L[ℝ] H) (hA : ∀ x v, A (T.op x v) = T.op x (A v))
    {v : H} (hv : IsCVec T v) : IsCVec T (A v) := by
  simpa only [IsCVec, Function.comp_def, hA] using A.continuous.comp hv

/-- A symmetric commuting operator also preserves the orthogonal complement, hence
commutes with the continuous projection. -/
theorem cProj_comm_of_symmetric (A : H →L[ℝ] H) (hs : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (hA : ∀ x v, A (T.op x v) = T.op x (A v)) (v : H) :
    T.cProj (A v) = A (T.cProj v) := by
  apply T.cProj_eq_of_decomp (T.isCVec_of_comm A hA (T.isCVec_cProj v))
  intro w hw
  rw [← map_sub, hs]
  exact T.isSVec_sProj v _ (T.isCVec_of_comm A hA hw)

end Projection

section Abelian

variable {G : Type*} [AddCommGroup G] (T : Action G H)

theorem op_comm (x y : G) (v : H) : T.op x (T.op y v) = T.op y (T.op x v) := by
  rw [← T.op_add, ← T.op_add, add_comm x y]

variable [TopologicalSpace G] [CompleteSpace H]

/-- All translations commute with the continuous projection. -/
theorem cProj_op (x : G) (v : H) : T.cProj (T.op x v) = T.op x (T.cProj v) :=
  T.cProj_intertwine T (T.op x) (Homeomorph.refl G) (T.op_comm x) v

theorem sProj_op (x : G) (v : H) : T.sProj (T.op x v) = T.op x (T.sProj v) := by
  rw [sProj_apply, sProj_apply, map_sub, cProj_op]

/-- The mixed matrix coefficients vanish: this splitting holds for arbitrary test and
orbit vectors, not just for diagonal coefficients. -/
theorem coeff_split (v h : H) (x : G) : inner ℝ v (T.op x h) =
    inner ℝ (T.cProj v) (T.op x (T.cProj h)) + inner ℝ (T.sProj v) (T.op x (T.sProj h)) := by
  rw [← T.cProj_op, ← T.sProj_op]
  have cross₁ := T.isSVec_sProj v _ (T.isCVec_cProj (T.op x h))
  have cross₂ := T.isSVec_sProj (T.op x h) _ (T.isCVec_cProj v)
  conv_lhs => rw [← T.cProj_add_sProj v, ← T.cProj_add_sProj (T.op x h)]
  simp only [inner_add_left, inner_add_right, cross₁, inner_eq_zero_symm.mp cross₂, add_zero,
    zero_add]

theorem continuous_coeff_cProj (v h : H) :
    Continuous (fun x => inner ℝ v (T.op x (T.cProj h))) :=
  continuous_const.inner (T.isCVec_cProj h)

end Abelian
end Action
end
end Erdos508.Radial
