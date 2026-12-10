import Mathlib
import Submission.P2Analytic.Classes

/-!
# Continuous vectors for lines in the plane

A `HNTemp.Motion` acts by real Hilbert-space isometries. The group laws and the
rotation/translation relation are algebraic: no continuity or measurability of
this action in its group parameters is assumed. Continuity in this file always
uses the ordinary topologies on `ℝ`, `ℂ` and the norm topology on the Hilbert space.

* `Motion.lineProj_commute` and `Motion.lineProj_comp_of_independent` describe the projections.
* `Motion.lineProj_eq_zero_of_rotationFixed` is the finite-directions Bessel argument on
  the globally singular part. It requires `a ≠ 0`: `Motion.lineSpace_zero` is `⊤`.
* `Motion.radial_kernel_reduction` packages the continuous kernel and the complementary
  cyclic motion in which no nonzero vector is continuous along any genuine line.
-/

noncomputable section
namespace HNTemp

/-- An action of the orientation-preserving plane motion group, specified on
translations and rotations. Products of operators act rightmost first. -/
structure Motion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : ℂ → E ≃ₗᵢ[ℝ] E
  U_zero (v : E) : U 0 v = v
  U_add (x y : ℂ) (v : E) : U (x + y) v = U x (U y v)
  R : Circle → E ≃ₗᵢ[ℝ] E
  R_one (v : E) : R 1 v = v
  R_mul (u w : Circle) (v : E) : R (u * w) v = R u (R w v)
  intertwine (u : Circle) (x : ℂ) (v : E) : R u (U x v) = U ((u : ℂ) * x) (R u v)

namespace Motion
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Motion E)

lemma U_comm (x y : ℂ) (v : E) : M.U x (M.U y v) = M.U y (M.U x v) := by
  rw [← M.U_add, add_comm, M.U_add]

@[simp] lemma U_symm_apply (x : ℂ) (v : E) : (M.U x).symm v = M.U (-x) v := by
  apply (M.U x).injective
  simp [← M.U_add, M.U_zero]

@[simp] lemma R_symm_apply (u : Circle) (v : E) : (M.R u).symm v = M.R u⁻¹ v := by
  apply (M.R u).injective
  simp [← M.R_mul, M.R_one]

/-- Strong continuity on the real line with velocity `a`. -/
def LineContinuous (a : ℂ) (v : E) : Prop := Continuous fun t : ℝ ↦ M.U (t • a) v

/-- Strong continuity of the orbit on the whole plane. -/
def GlobalContinuous (v : E) : Prop := Continuous fun z : ℂ ↦ M.U z v

def RotationFixed (v : E) : Prop := ∀ u : Circle, M.R u v = v

/-- The real autocorrelation (orbit kernel); it need not be measurable. -/
def kernel (f : E) (x : ℂ) : ℝ := ⟪M.U x f, f⟫

@[simp] lemma kernel_zero (f : E) : M.kernel f 0 = ‖f‖ ^ 2 := by
  rw [kernel, M.U_zero, real_inner_self_eq_norm_sq]

lemma kernel_rotate {f : E} (hf : M.RotationFixed f) (u : Circle) (x : ℂ) :
    M.kernel f ((u : ℂ) * x) = M.kernel f x := by
  calc
    _ = ⟪M.U ((u : ℂ) * x) (M.R u f), M.R u f⟫ := by rw [hf]; rfl
    _ = _ := by rw [← M.intertwine, (M.R u).inner_map_map]; rfl

/-- Radiality expressed without choosing a parametrization of the circle. -/
lemma kernel_eq_of_norm_eq {f : E} (hf : M.RotationFixed f) {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    M.kernel f x = M.kernel f y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by simpa [hx] using h.symm)
    rw [hx, hy]
  let u : Circle := ⟨y / x, mem_sphere_zero_iff_norm.mpr (by rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr hx)])⟩
  have hu : (u : ℂ) * x = y := div_mul_cancel₀ y hx
  rw [← hu, M.kernel_rotate hf]

/-- A strong orbit of an additive parameter is continuous everywhere iff it
tends to the vector at the origin. The parameter homomorphism need not be continuous. -/
lemma continuous_orbit_iff_tendsto_zero {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (p : G →+ ℂ) (v : E) : Continuous (fun x ↦ M.U (p x) v) ↔ Tendsto (fun x ↦ M.U (p x) v) (𝓝 0) (𝓝 v) := by
  refine ⟨fun h ↦ by simpa [M.U_zero] using h.tendsto 0, fun h ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  have hx : Tendsto (fun y : G ↦ y - x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : G ↦ y - x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x
  exact (((M.U (p x)).continuous.tendsto v).comp (h.comp hx)).congr' (Eventually.of_forall fun y ↦ by
    simp [Function.comp_def, ← M.U_add])

lemma lineContinuous_iff_tendsto (a : ℂ) (v : E) :
    M.LineContinuous a v ↔ Tendsto (fun t : ℝ ↦ M.U (t • a) v) (𝓝 0) (𝓝 v) :=
  M.continuous_orbit_iff_tendsto_zero (⟨⟨(· • a), zero_smul ℝ a⟩, (add_smul · · a)⟩ : ℝ →+ ℂ) v

lemma globalContinuous_iff_tendsto (v : E) :
    M.GlobalContinuous v ↔ Tendsto (fun z : ℂ ↦ M.U z v) (𝓝 0) (𝓝 v) :=
  M.continuous_orbit_iff_tendsto_zero (AddMonoidHom.id ℂ) v

lemma dist_U_self_sq (z : ℂ) (v : E) : dist (M.U z v) v ^ 2 = 2 * (‖v‖ ^ 2 - M.kernel v z) := by
  rw [dist_eq_norm, norm_sub_sq_real, (M.U z).norm_map, kernel]
  ring

/-- Scalar criterion for strong convergence; no measurability and no choice of a sequence. -/
lemma tendsto_U_iff_kernel {X : Type*} {l : Filter X} (p : X → ℂ) (v : E) :
    Tendsto (fun x ↦ M.U (p x) v) l (𝓝 v) ↔ Tendsto (fun x ↦ M.kernel v (p x)) l (𝓝 (‖v‖ ^ 2)) := by
  constructor
  · intro h
    simpa only [kernel, real_inner_self_eq_norm_sq] using h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  · intro h
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h' : Tendsto (fun x ↦ 2 * (‖v‖ ^ 2 - M.kernel v (p x))) l (𝓝 (2 * (‖v‖ ^ 2 - ‖v‖ ^ 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h)
    simpa only [← M.dist_U_self_sq, Real.sqrt_sq dist_nonneg, sub_self, mul_zero, Real.sqrt_zero] using h'.sqrt

lemma lineContinuous_iff_kernel_tendsto (a : ℂ) (v : E) :
    M.LineContinuous a v ↔ Tendsto (fun t : ℝ ↦ M.kernel v (t • a)) (𝓝 0) (𝓝 (‖v‖ ^ 2)) :=
  (M.lineContinuous_iff_tendsto a v).trans (M.tendsto_U_iff_kernel _ v)

lemma globalContinuous_iff_kernel_tendsto (v : E) :
    M.GlobalContinuous v ↔ Tendsto (M.kernel v) (𝓝 0) (𝓝 (‖v‖ ^ 2)) :=
  (M.globalContinuous_iff_tendsto v).trans (M.tendsto_U_iff_kernel id v)

/-- Strong continuity along any parametrization is a closed linear condition on
vectors: norm convergence gives *uniform* convergence of the parametrized orbits. -/
def continuousAlongSpace {X : Type*} [TopologicalSpace X] (p : X → ℂ) : ClosedSubmodule ℝ E where
  carrier := {v | Continuous (fun x ↦ M.U (p x) v)}
  zero_mem' := by simpa using (continuous_const : Continuous (fun _ : X ↦ (0 : E)))
  add_mem' := by
    intro v w hv hw
    exact (hv.add hw).congr fun x ↦ ((M.U (p x)).map_add v w).symm
  smul_mem' := by
    intro r v hv
    exact (hv.const_smul r).congr fun x ↦ ((M.U (p x)).map_smul r v).symm
  isClosed' := by
    refine IsSeqClosed.isClosed fun s v hs hv ↦ ?_
    have h : TendstoUniformly (fun n x ↦ M.U (p x) (s n)) (fun x ↦ M.U (p x) v) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
      exact fun x ↦ by rw [(M.U (p x)).dist_map, dist_comm]; exact hn
    exact h.continuous (Eventually.of_forall hs).frequently

def lineSpace (a : ℂ) : ClosedSubmodule ℝ E := M.continuousAlongSpace (fun t : ℝ ↦ t • a)

def globalSpace : ClosedSubmodule ℝ E := M.continuousAlongSpace id

@[simp] lemma mem_lineSpace (a : ℂ) (v : E) : v ∈ M.lineSpace a ↔ M.LineContinuous a v := Iff.rfl
@[simp] lemma mem_globalSpace (v : E) : v ∈ M.globalSpace ↔ M.GlobalContinuous v := Iff.rfl

lemma globalSpace_le_lineSpace (a : ℂ) : M.globalSpace ≤ M.lineSpace a :=
  fun _ hv ↦ (show Continuous _ from hv).comp (continuous_id.smul continuous_const)

@[simp] lemma lineSpace_zero : M.lineSpace 0 = ⊤ := by
  apply top_unique
  intro v _
  show Continuous (fun t : ℝ ↦ M.U (t • (0 : ℂ)) v)
  simpa only [smul_zero, M.U_zero] using (continuous_const : Continuous fun _ : ℝ ↦ v)

/-- Reparametrizing a nonzero real multiple does not change the line space. -/
lemma lineSpace_smul (a : ℂ) {r : ℝ} (hr : r ≠ 0) : M.lineSpace (r • a) = M.lineSpace a := by
  have hle (c : ℝ) (z : ℂ) : M.lineSpace z ≤ M.lineSpace (c • z) := by
    intro v (hv : Continuous (fun t : ℝ ↦ M.U (t • z) v))
    show Continuous (fun t : ℝ ↦ M.U (t • c • z) v)
    exact (hv.comp (continuous_id.mul (continuous_const (y := c)))).congr fun t ↦ by
      change M.U ((t * c) • z) v = _
      rw [← smul_smul]
  exact le_antisymm (by simpa [hr] using hle r⁻¹ (r • a)) (hle r a)

lemma U_mem_continuousAlongSpace {X : Type*} [TopologicalSpace X] {p : X → ℂ} {v : E}
    (hv : v ∈ M.continuousAlongSpace p) (z : ℂ) : M.U z v ∈ M.continuousAlongSpace p :=
  ((M.U z).continuous.comp hv).congr fun x ↦ M.U_comm z (p x) v

lemma U_mem_lineSpace {a : ℂ} {v : E} (hv : v ∈ M.lineSpace a) (z : ℂ) :
    M.U z v ∈ M.lineSpace a := M.U_mem_continuousAlongSpace hv z

lemma U_mem_globalSpace {v : E} (hv : v ∈ M.globalSpace) (z : ℂ) :
    M.U z v ∈ M.globalSpace := M.U_mem_continuousAlongSpace hv z

/-- Translating two displacements costs at most the sum of the two orbit distances. -/
lemma dist_U_add_le (v : E) (x y x' y' : ℂ) :
    dist (M.U (x+y) v) (M.U (x'+y') v) ≤ dist (M.U x v) (M.U x' v) + dist (M.U y v) (M.U y' v) := by
  calc
    _ ≤ dist (M.U (x+y) v) (M.U (x'+y) v) + dist (M.U (x'+y) v) (M.U (x'+y') v) := dist_triangle ..
    _ = _ := by
      congr 1
      · rw [add_comm x y, add_comm x' y, M.U_add, M.U_add, (M.U y).dist_map]
      · rw [M.U_add, M.U_add, (M.U x').dist_map]

/-- No joint continuity of the action is needed to add two continuous orbits. -/
lemma continuous_U_add {X : Type*} [TopologicalSpace X] {p q : X → ℂ} {v : E}
    (hp : Continuous fun x ↦ M.U (p x) v) (hq : Continuous fun x ↦ M.U (q x) v) :
    Continuous fun x ↦ M.U (p x + q x) v := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp (hp.tendsto x) _ (half_pos hε),
    Metric.tendsto_nhds.mp (hq.tendsto x) _ (half_pos hε)] with y hy₁ hy₂
  exact (M.dist_U_add_le v _ _ _ _).trans_lt ((add_lt_add hy₁ hy₂).trans_eq (add_halves ε))

/-- Two independent line velocities form a real basis with continuous coordinates. -/
theorem lineSpace_inf_of_independent {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) :
    M.lineSpace a ⊓ M.lineSpace b = M.globalSpace := by
  refine le_antisymm ?_ (le_inf (M.globalSpace_le_lineSpace a) (M.globalSpace_le_lineSpace b))
  intro v ⟨(ha : M.LineContinuous a v), (hb : M.LineContinuous b v)⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hab (by simp)
  have hB : ⇑B = ![a, b] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  have hd (z : ℂ) : B.coord 0 z • a + B.coord 1 z • b = z := by
    simpa [Fin.sum_univ_two, hB, Module.Basis.coord_apply] using B.sum_repr z
  exact (M.continuous_U_add (ha.comp (B.coord 0).continuous_of_finiteDimensional)
    (hb.comp (B.coord 1).continuous_of_finiteDimensional)).congr fun z ↦ congrArg (M.U · v) (hd z)

lemma globalContinuous_iff_forall_lineContinuous (v : E) :
    M.GlobalContinuous v ↔ ∀ a : ℂ, M.LineContinuous a v := by
  refine ⟨fun hv a ↦ M.globalSpace_le_lineSpace a hv, fun h ↦ ?_⟩
  change v ∈ M.globalSpace
  have hi : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  rw [← M.lineSpace_inf_of_independent hi]
  exact ⟨h _, h _⟩

section Projections
variable [CompleteSpace E]

/-- Orthogonal projection in the ambient Hilbert space (not a subtype-valued map). -/
def lineProj (a : ℂ) : E →L[ℝ] E := (M.lineSpace a).toSubmodule.starProjection

def globalProj : E →L[ℝ] E := M.globalSpace.toSubmodule.starProjection

lemma lineProj_mem (a : ℂ) (v : E) : M.lineProj a v ∈ M.lineSpace a :=
  (M.lineSpace a).toSubmodule.starProjection_apply_mem v

lemma globalProj_mem (v : E) : M.globalProj v ∈ M.globalSpace :=
  M.globalSpace.toSubmodule.starProjection_apply_mem v

lemma lineProj_eq_self_iff {a : ℂ} {v : E} : M.lineProj a v = v ↔ M.LineContinuous a v :=
  Submodule.starProjection_eq_self_iff

lemma globalProj_eq_self_iff {v : E} : M.globalProj v = v ↔ M.GlobalContinuous v :=
  Submodule.starProjection_eq_self_iff

lemma lineProj_eq_zero_iff {a : ℂ} {v : E} : M.lineProj a v = 0 ↔ v ∈ (M.lineSpace a)ᗮ :=
  (M.lineSpace a).toSubmodule.starProjection_apply_eq_zero_iff

lemma globalProj_eq_zero_iff {v : E} : M.globalProj v = 0 ↔ v ∈ M.globalSpaceᗮ :=
  M.globalSpace.toSubmodule.starProjection_apply_eq_zero_iff

/-- An isometry carrying `S` onto `T` intertwines their orthogonal projections. -/
private lemma project_isometry (S T : ClosedSubmodule ℝ E) (e : E ≃ₗᵢ[ℝ] E)
    (h : ∀ v ∈ S, e v ∈ T) (h' : ∀ w ∈ T, e.symm w ∈ S) (v : E) :
    T.toSubmodule.starProjection (e v) = e (S.toSubmodule.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (S.toSubmodule.starProjection_apply_mem v))
  intro w hw
  rw [← e.map_sub, e.inner_map_eq_flip]
  exact S.toSubmodule.starProjection_inner_eq_zero _ _ (h' _ hw)

private lemma continuousAlongProj_U {X : Type*} [TopologicalSpace X] (p : X → ℂ) (z : ℂ) (v : E) :
    (M.continuousAlongSpace p).toSubmodule.starProjection (M.U z v) =
      M.U z ((M.continuousAlongSpace p).toSubmodule.starProjection v) :=
  project_isometry _ _ _ (fun _ hv ↦ M.U_mem_continuousAlongSpace hv z)
    (fun w hw ↦ by rw [M.U_symm_apply]; exact M.U_mem_continuousAlongSpace hw _) v

lemma lineProj_U (a z : ℂ) (v : E) : M.lineProj a (M.U z v) = M.U z (M.lineProj a v) :=
  M.continuousAlongProj_U _ z v

lemma globalProj_U (z : ℂ) (v : E) : M.globalProj (M.U z v) = M.U z (M.globalProj v) :=
  M.continuousAlongProj_U _ z v

lemma lineProj_mem_lineSpace (a : ℂ) {b : ℂ} {v : E} (hv : v ∈ M.lineSpace b) :
    M.lineProj a v ∈ M.lineSpace b :=
  ((M.lineProj a).continuous.comp hv).congr fun t ↦ M.lineProj_U a (t • b) v

/-- Every pair of line projections commutes, including degenerate directions. -/
theorem lineProj_comm (a b : ℂ) (v : E) : M.lineProj a (M.lineProj b v) = M.lineProj b (M.lineProj a v) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (M.lineProj_mem_lineSpace a (M.lineProj_mem b v))
  intro w hw
  rw [← (M.lineProj a).map_sub]
  change ⟪(M.lineSpace a).toSubmodule.starProjection _, w⟫ = 0
  rw [(M.lineSpace a).toSubmodule.inner_starProjection_left_eq_right]
  exact (M.lineSpace b).toSubmodule.starProjection_inner_eq_zero _ _ (M.lineProj_mem_lineSpace a hw)

lemma lineProj_commute (a b : ℂ) : Commute (M.lineProj a) (M.lineProj b) := by
  ext v
  exact M.lineProj_comm a b v

/-- For transversal real lines the product projects onto precisely the globally continuous part. -/
theorem lineProj_comp_of_independent {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) :
    (M.lineProj a).comp (M.lineProj b) = M.globalProj := by
  ext v
  change M.lineProj a (M.lineProj b v) = M.globalProj v
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change M.lineProj a (M.lineProj b v) ∈ M.globalSpace
    rw [← M.lineSpace_inf_of_independent hab]
    exact ⟨M.lineProj_mem _ _, M.lineProj_mem_lineSpace a (M.lineProj_mem b v)⟩
  · intro w hw
    change ⟪v - M.lineProj a (M.lineProj b v), w⟫ = 0
    rw [show v - M.lineProj a (M.lineProj b v) = (v - M.lineProj b v) +
      (M.lineProj b v - M.lineProj a (M.lineProj b v)) by abel, inner_add_left]
    have h₁ : ⟪v - M.lineProj b v, w⟫ = 0 :=
      (M.lineSpace b).toSubmodule.starProjection_inner_eq_zero _ _ (M.globalSpace_le_lineSpace b hw)
    have h₂ : ⟪M.lineProj b v - M.lineProj a (M.lineProj b v), w⟫ = 0 :=
      (M.lineSpace a).toSubmodule.starProjection_inner_eq_zero _ _ (M.globalSpace_le_lineSpace a hw)
    rw [h₁, h₂, add_zero]

lemma lineProj_lineProj_of_independent {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) (v : E) :
    M.lineProj a (M.lineProj b v) = M.globalProj v :=
  DFunLike.congr_fun (M.lineProj_comp_of_independent hab) v

/-! ## Rotation covariance and the finite Bessel bound -/

omit [CompleteSpace E] in
lemma R_mem_lineSpace (u : Circle) {a : ℂ} {v : E} (hv : v ∈ M.lineSpace a) :
    M.R u v ∈ M.lineSpace ((u : ℂ) * a) :=
  ((M.R u).continuous.comp hv).congr fun t ↦ by
    change M.R u (M.U (t • a) v) = _
    rw [M.intertwine, mul_smul_comm]

omit [CompleteSpace E] in
lemma R_mem_globalSpace (u : Circle) {v : E} (hv : v ∈ M.globalSpace) :
    M.R u v ∈ M.globalSpace := by
  have h : Continuous fun z : ℂ ↦ M.U ((u : ℂ)⁻¹ * z) v :=
    (show M.GlobalContinuous v from hv).comp (continuous_const.mul continuous_id)
  exact ((M.R u).continuous.comp h).congr fun z ↦ by
    simp [M.intertwine]

lemma lineProj_R (u : Circle) (a : ℂ) (v : E) :
    M.lineProj ((u : ℂ) * a) (M.R u v) = M.R u (M.lineProj a v) := by
  apply project_isometry _ _ _ (fun _ hv ↦ M.R_mem_lineSpace u hv)
  intro w hw
  rw [M.R_symm_apply]
  simpa [← mul_assoc] using M.R_mem_lineSpace u⁻¹ hw

lemma globalProj_R (u : Circle) (v : E) : M.globalProj (M.R u v) = M.R u (M.globalProj v) := by
  apply project_isometry _ _ _ (fun _ hv ↦ M.R_mem_globalSpace u hv)
  intro w hw
  rw [M.R_symm_apply]
  exact M.R_mem_globalSpace _ hw

lemma lineProj_smul (a : ℂ) {r : ℝ} (hr : r ≠ 0) : M.lineProj (r • a) = M.lineProj a :=
  congrArg (fun S : ClosedSubmodule ℝ E ↦ S.toSubmodule.starProjection) (M.lineSpace_smul a hr)

/-- For a rotation-fixed vector every genuine line projection has the same norm. -/
lemma norm_lineProj_eq_of_rotationFixed {f : E} (hf : M.RotationFixed f) {a : ℂ} (ha : a ≠ 0) :
    ‖M.lineProj a f‖ = ‖M.lineProj 1 f‖ := by
  let u : Circle := ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) ha)⟩
  have h := M.lineProj_R u 1 f
  rw [mul_one, hf] at h
  change M.lineProj (‖a‖⁻¹ • a) f = _ at h
  rw [M.lineProj_smul a (inv_ne_zero (norm_ne_zero_iff.mpr ha))] at h
  rw [h, (M.R u).norm_map]

lemma inner_lineProj_lineProj_of_independent {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) (v w : E) :
    ⟪M.lineProj a v, M.lineProj b w⟫ = ⟪v, M.globalProj w⟫ := by
  calc
    _ = ⟪v, M.lineProj a (M.lineProj b w)⟫ := (M.lineSpace a).toSubmodule.inner_starProjection_left_eq_right ..
    _ = _ := by rw [M.lineProj_lineProj_of_independent hab]

lemma inner_self_lineProj (a : ℂ) (v : E) : ⟪v, M.lineProj a v⟫ = ‖M.lineProj a v‖ ^ 2 := by
  have h : ⟪v - M.lineProj a v, M.lineProj a v⟫ = 0 :=
    (M.lineSpace a).toSubmodule.starProjection_inner_eq_zero _ _ (M.lineProj_mem a v)
  rwa [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at h

/-- Finite Bessel bound on the singular part. Pairwise independence is only
required *within* the finite set `s`. No separability of `E` is needed. -/
theorem sum_norm_sq_lineProj_le {ι : Type*} (s : Finset ι) (d : ι → ℂ) {f : E}
    (hf : f ∈ M.globalSpaceᗮ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → LinearIndependent ℝ ![d i, d j]) :
    ∑ i ∈ s, ‖M.lineProj (d i) f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let p (i : ι) := M.lineProj (d i) f
  let g := ∑ i ∈ s, p i
  have hfg : ⟪f, g⟫ = ∑ i ∈ s, ‖p i‖ ^ 2 := by simp only [g, p, inner_sum, M.inner_self_lineProj]
  have hgg : ‖g‖ ^ 2 = ∑ i ∈ s, ‖p i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    change ⟪p i, ∑ j ∈ s, p j⟫ = _
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
    intro j hj hji
    rw [M.inner_lineProj_lineProj_of_independent (hd i hi j hj hji.symm),
      M.globalProj_eq_zero_iff.mpr hf, inner_zero_right]
  have h := sq_nonneg ‖f - g‖
  rw [norm_sub_sq_real, hfg, hgg] at h
  linarith

private lemma slope_ne_zero (n : ℕ) : (⟨1, n⟩ : ℂ) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.re h

private lemma slope_independent {i j : ℕ} (hij : i ≠ j) :
    LinearIndependent ℝ ![(⟨1, i⟩ : ℂ), (⟨1, j⟩ : ℂ)] := by
  apply linearIndependent_fin2.mpr
  change (⟨1, j⟩ : ℂ) ≠ 0 ∧ ∀ r : ℝ, r • (⟨1, j⟩ : ℂ) ≠ ⟨1, i⟩
  refine ⟨slope_ne_zero j, fun r h ↦ ?_⟩
  have hr : r = 1 := by simpa using congrArg Complex.re h
  have hji : (j : ℝ) = i := by simpa [hr] using congrArg Complex.im h
  exact hij (by exact_mod_cast hji.symm)

/-- A rotation-fixed vector orthogonal to the global continuous part has zero
projection onto *each* nonzero direction, not just almost every direction. -/
theorem lineProj_eq_zero_of_rotationFixed {f : E} (hr : M.RotationFixed f) (hf : f ∈ M.globalSpaceᗮ)
    {a : ℂ} (ha : a ≠ 0) : M.lineProj a f = 0 := by
  apply norm_eq_zero.mp
  rw [M.norm_lineProj_eq_of_rotationFixed hr ha]
  by_contra h
  have hp : 0 < ‖M.lineProj 1 f‖ ^ 2 := sq_pos_of_ne_zero h
  obtain ⟨n, hn⟩ := exists_lt_nsmul hp (‖f‖ ^ 2)
  apply hn.not_ge
  have hb := M.sum_norm_sq_lineProj_le (Finset.range n) (fun i : ℕ ↦ (⟨1, i⟩ : ℂ)) hf
    (fun _ _ _ _ hij ↦ slope_independent hij)
  simpa [M.norm_lineProj_eq_of_rotationFixed hr (slope_ne_zero _)] using hb

end Projections

/-! ## Closed cyclic subspaces and restricted actions -/

/-- The closed real linear span of all translates of `f`. -/
def cyclic (f : E) : ClosedSubmodule ℝ E := (Submodule.span ℝ (Set.range fun z ↦ M.U z f)).closure

lemma cyclic_le_iff {f : E} {S : ClosedSubmodule ℝ E} : M.cyclic f ≤ S ↔ ∀ z, M.U z f ∈ S := by
  rw [cyclic, Submodule.closure_le, Submodule.span_le, Set.range_subset_iff]
  rfl

lemma translate_mem_cyclic (z : ℂ) (f : E) : M.U z f ∈ M.cyclic f := M.cyclic_le_iff.mp le_rfl z

lemma self_mem_cyclic (f : E) : f ∈ M.cyclic f := by simpa [M.U_zero] using M.translate_mem_cyclic 0 f

lemma U_mem_cyclic {f v : E} (hv : v ∈ M.cyclic f) (z : ℂ) : M.U z v ∈ M.cyclic f := by
  let S := (M.cyclic f).comap (M.U z).toContinuousLinearEquiv.toContinuousLinearMap
  suffices h : M.cyclic f ≤ S from h hv
  exact M.cyclic_le_iff.mpr fun x ↦ by
    change M.U z (M.U x f) ∈ M.cyclic f
    rw [← M.U_add]
    exact M.translate_mem_cyclic _ _

lemma R_mem_cyclic {f v : E} (hr : M.RotationFixed f) (hv : v ∈ M.cyclic f) (u : Circle) :
    M.R u v ∈ M.cyclic f := by
  let S := (M.cyclic f).comap (M.R u).toContinuousLinearEquiv.toContinuousLinearMap
  suffices h : M.cyclic f ≤ S from h hv
  exact M.cyclic_le_iff.mpr fun x ↦ by
    change M.R u (M.U x f) ∈ M.cyclic f
    rw [M.intertwine, hr]
    exact M.translate_mem_cyclic _ _

private def restrictIsometry (S : Submodule ℝ E) (e : E ≃ₗᵢ[ℝ] E)
    (h : ∀ v ∈ S, e v ∈ S) (h' : ∀ v ∈ S, e.symm v ∈ S) : S ≃ₗᵢ[ℝ] S where
  toFun v := ⟨e v, h _ v.property⟩
  invFun v := ⟨e.symm v, h' _ v.property⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v)
  right_inv v := Subtype.ext (e.apply_symm_apply v)
  map_add' v w := Subtype.ext (e.map_add v w)
  map_smul' r v := Subtype.ext (e.map_smul r v)
  norm_map' v := e.norm_map v

/-- Restrict a motion to any submodule invariant under the two actions. -/
def restrict (S : Submodule ℝ E) (hU : ∀ z v, v ∈ S → M.U z v ∈ S)
    (hR : ∀ u v, v ∈ S → M.R u v ∈ S) : Motion S where
  U z := restrictIsometry S (M.U z) (hU z) fun v hv ↦ by rw [M.U_symm_apply]; exact hU _ _ hv
  U_zero v := Subtype.ext (M.U_zero _)
  U_add z w v := Subtype.ext (M.U_add z w _)
  R u := restrictIsometry S (M.R u) (hR u) fun v hv ↦ by rw [M.R_symm_apply]; exact hR _ _ hv
  R_one v := Subtype.ext (M.R_one _)
  R_mul u w v := Subtype.ext (M.R_mul u w _)
  intertwine u z v := Subtype.ext (M.intertwine u z _)

/-- Carrier with the induced real inner product space and completeness instance. -/
abbrev CyclicSpace (f : E) := ↥((M.cyclic f).toSubmodule)

instance [CompleteSpace E] (f : E) : CompleteSpace (M.CyclicSpace f) := (M.cyclic f).isClosed.completeSpace_coe

/-- The motion on the translation-cyclic subspace of a rotation-fixed vector. -/
def cyclicMotion {f : E} (hr : M.RotationFixed f) : Motion (M.CyclicSpace f) :=
  M.restrict _ (fun z _ hv ↦ M.U_mem_cyclic hv z) (fun u _ hv ↦ M.R_mem_cyclic hr hv u)

@[simp] lemma cyclicMotion_U_coe {f : E} (hr : M.RotationFixed f) (z : ℂ) (v : M.CyclicSpace f) :
    ((M.cyclicMotion hr).U z v : E) = M.U z (v : E) := rfl

@[simp] lemma cyclicMotion_R_coe {f : E} (hr : M.RotationFixed f) (u : Circle) (v : M.CyclicSpace f) :
    ((M.cyclicMotion hr).R u v : E) = M.R u (v : E) := rfl

lemma cyclicMotion_lineContinuous_iff {f : E} (hr : M.RotationFixed f) (a : ℂ) (v : M.CyclicSpace f) :
    (M.cyclicMotion hr).LineContinuous a v ↔ M.LineContinuous a (v : E) :=
  ⟨fun h ↦ continuous_subtype_val.comp h, fun h ↦ h.subtype_mk _⟩

/-- The distinguished cyclic vector, as a vector in its own orbit space. -/
def cyclicGenerator (f : E) : M.CyclicSpace f := ⟨f, M.self_mem_cyclic f⟩

lemma rotationFixed_cyclicGenerator {f : E} (hr : M.RotationFixed f) :
    (M.cyclicMotion hr).RotationFixed (M.cyclicGenerator f) := fun u ↦ Subtype.ext (hr u)

@[simp] lemma kernel_cyclicGenerator {f : E} (hr : M.RotationFixed f) (x : ℂ) :
    (M.cyclicMotion hr).kernel (M.cyclicGenerator f) x = M.kernel f x := rfl

lemma cyclic_cyclicGenerator {f : E} (hr : M.RotationFixed f) :
    (M.cyclicMotion hr).cyclic (M.cyclicGenerator f) = ⊤ := by
  let S := (M.cyclicMotion hr).cyclic (M.cyclicGenerator f)
  let T : ClosedSubmodule ℝ E := ⟨S.toSubmodule.map (M.cyclic f).toSubmodule.subtype,
    (M.cyclic f).isClosed.isClosedMap_subtype_val _ S.isClosed⟩
  have h : M.cyclic f ≤ T := M.cyclic_le_iff.mpr fun z ↦
    ⟨_, (M.cyclicMotion hr).translate_mem_cyclic z (M.cyclicGenerator f), rfl⟩
  apply top_unique
  intro v _
  obtain ⟨w, hw, he⟩ := h v.property
  exact (Subtype.ext he : w = v) ▸ hw

section Singular
variable [CompleteSpace E]

lemma cyclic_le_orthogonal_of_lineProj_eq_zero {f : E} {a : ℂ} (hf : M.lineProj a f = 0) :
    M.cyclic f ≤ (M.lineSpace a)ᗮ := by
  refine M.cyclic_le_iff.mpr fun z ↦ M.lineProj_eq_zero_iff.mp ?_
  rw [M.lineProj_U, hf, map_zero]

/-- In the cyclic subspace of a rotation-fixed singular vector, every
line-continuous vector (for even a single nonzero line) is zero. -/
theorem eq_zero_of_mem_cyclic_of_lineContinuous {f : E} (hr : M.RotationFixed f) (hf : f ∈ M.globalSpaceᗮ)
    {a : ℂ} (ha : a ≠ 0) {v : E} (hv : v ∈ M.cyclic f) (hc : M.LineContinuous a v) : v = 0 :=
  (M.lineProj_eq_self_iff.mpr hc).symm.trans <| M.lineProj_eq_zero_iff.mpr <|
    M.cyclic_le_orthogonal_of_lineProj_eq_zero (M.lineProj_eq_zero_of_rotationFixed hr hf ha) hv

lemma lineSpace_cyclicMotion_eq_bot {f : E} (hr : M.RotationFixed f) (hf : f ∈ M.globalSpaceᗮ)
    {a : ℂ} (ha : a ≠ 0) : (M.cyclicMotion hr).lineSpace a = ⊥ := by
  apply bot_unique
  intro v hv
  exact Subtype.ext (M.eq_zero_of_mem_cyclic_of_lineContinuous hr hf ha v.property
    ((M.cyclicMotion_lineContinuous_iff hr a v).mp hv))

/-- Singular component relative to the ordinary topology of translations. -/
def singular (f : E) : E := f - M.globalProj f

lemma singular_mem (f : E) : M.singular f ∈ M.globalSpaceᗮ :=
  M.globalSpace.toSubmodule.sub_starProjection_mem_orthogonal f

lemma U_singular (z : ℂ) (f : E) : M.U z (M.singular f) = M.singular (M.U z f) := by
  simp only [singular, map_sub, M.globalProj_U]

lemma R_singular (u : Circle) (f : E) : M.R u (M.singular f) = M.singular (M.R u f) := by
  simp only [singular, map_sub, M.globalProj_R]

lemma rotationFixed_globalProj {f : E} (hr : M.RotationFixed f) : M.RotationFixed (M.globalProj f) :=
  fun u ↦ by rw [← M.globalProj_R, hr]

lemma rotationFixed_singular {f : E} (hr : M.RotationFixed f) : M.RotationFixed (M.singular f) :=
  fun u ↦ by rw [M.R_singular, hr]

/-- For a rotation-fixed vector not assumed singular, the projection along
any one nonzero line already gives its entire globally continuous part. -/
theorem lineProj_eq_globalProj_of_rotationFixed {f : E} (hr : M.RotationFixed f) {a : ℂ} (ha : a ≠ 0) :
    M.lineProj a f = M.globalProj f := by
  have h := M.lineProj_eq_zero_of_rotationFixed (M.rotationFixed_singular hr) (M.singular_mem f) ha
  simpa only [singular, map_sub, M.lineProj_eq_self_iff.mpr (M.globalSpace_le_lineSpace a (M.globalProj_mem f)),
    sub_eq_zero] using h

/-- Ready-to-use Hilbert representation for the subsequent singular-kernel argument. -/
abbrev singularMotion {f : E} (hr : M.RotationFixed f) : Motion (M.CyclicSpace (M.singular f)) :=
  M.cyclicMotion (M.rotationFixed_singular hr)

theorem lineSpace_singularMotion_eq_bot {f : E} (hr : M.RotationFixed f) {a : ℂ} (ha : a ≠ 0) :
    (M.singularMotion hr).lineSpace a = ⊥ :=
  M.lineSpace_cyclicMotion_eq_bot _ (M.singular_mem f) ha

/-- Orthogonal decomposition of the orbit kernel; the mixed terms vanish
for every displacement, without hypotheses on `f`. -/
theorem kernel_split (f : E) (z : ℂ) :
    M.kernel f z = M.kernel (M.globalProj f) z + M.kernel (M.singular f) z := by
  let p := M.globalProj f
  let s := M.singular f
  have he : p + s = f := by simp [p, s, singular]
  have hps : ⟪M.U z p, s⟫ = 0 := M.singular_mem f _ (M.U_mem_globalSpace (M.globalProj_mem f) z)
  have hsp : ⟪M.U z s, p⟫ = 0 := by
    rw [show M.U z s = M.singular (M.U z f) from M.U_singular z f, real_inner_comm]
    exact M.singular_mem _ _ (M.globalProj_mem f)
  calc
    _ = ⟪M.U z (p + s), p + s⟫ := by rw [he]; rfl
    _ = _ := by simp only [map_add, inner_add_left, inner_add_right, hps, hsp, zero_add, add_zero]; rfl

lemma continuous_kernel_globalProj (f : E) : Continuous (M.kernel (M.globalProj f)) :=
  (show M.GlobalContinuous (M.globalProj f) from M.globalProj_mem f).inner continuous_const

/-- Hilbert reduction for a radial kernel coming from a rotation-fixed vector.
The remaining radial classification problem is on the actual Hilbert space
`M.CyclicSpace (M.singular f)` with a fixed, cyclic generator and no continuous
vectors along any nonzero direction. This does not assert off-origin vanishing. -/
theorem radial_kernel_reduction {f : E} (hr : M.RotationFixed f) :
    let A := M.singularMotion hr
    let s := M.cyclicGenerator (M.singular f)
    M.RotationFixed (M.globalProj f) ∧ Continuous (M.kernel (M.globalProj f)) ∧
      (∀ z, M.kernel f z = M.kernel (M.globalProj f) z + A.kernel s z) ∧
      A.RotationFixed s ∧ A.cyclic s = ⊤ ∧ ∀ a : ℂ, a ≠ 0 → A.lineSpace a = ⊥ :=
  ⟨M.rotationFixed_globalProj hr, M.continuous_kernel_globalProj f, M.kernel_split f,
    M.rotationFixed_cyclicGenerator _, M.cyclic_cyclicGenerator _, fun _ ↦ M.lineSpace_singularMotion_eq_bot hr⟩

end Singular

end Motion
end HNTemp
