import Mathlib
import Submission.Flags21

/-! Spectral-free decomposition of vectors in a unitary representation of a discrete
rational vector space into their rational-line continuous and line-orthogonal parts. -/

noncomputable section
namespace HN.LineContinuity
open Filter Topology Set Submodule
open scoped InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- No continuity of the family of translation operators is assumed. -/
structure Trans (A 𝕜 E : Type*) [AddCommGroup A] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] where
  act : A → E ≃ₗᵢ[𝕜] E
  act_zero (x : E) : act 0 x = x
  act_add (a b : A) (x : E) : act (a+b) x = act a (act b x)

variable (T : Trans A 𝕜 E)

theorem Trans.act_comm (u v : A) (e : E) : T.act u (T.act v e) = T.act v (T.act u e) := by
  rw [← T.act_add, add_comm, T.act_add]

/-- The vector subspace whose orbit trajectories in a given isometry-family are continuous. -/
def contSub {I : Type*} [TopologicalSpace I] (U : I → E ≃ₗᵢ[𝕜] E) : Submodule 𝕜 E where
  carrier := {f | Continuous fun i => U i f}
  zero_mem' := by simpa using (continuous_const (X := I) (y := (0 : E)))
  add_mem' {f g} hf hg := by simp only [Set.mem_ofPred_eq, map_add]; exact hf.add hg
  smul_mem' c f hf := by simp only [Set.mem_ofPred_eq, map_smul]; exact hf.const_smul c

@[simp] theorem mem_contSub {I : Type*} [TopologicalSpace I] (U : I → E ≃ₗᵢ[𝕜] E) (x : E) :
    x ∈ contSub U ↔ Continuous fun i => U i x := Iff.rfl

theorem isClosed_contSub {I : Type*} [TopologicalSpace I] (U : I → E ≃ₗᵢ[𝕜] E) :
    IsClosed (contSub U : Set E) := by
  apply IsSeqClosed.isClosed
  intro f x hf hx
  change Continuous (fun i => U i x)
  have h : TendstoUniformly (fun n i => U i (f n)) (fun i => U i x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hx ε hε)] with n hn i
    simpa [dist_comm] using hn
  exact h.continuous (Frequently.of_forall hf)

instance {I : Type*} [TopologicalSpace I] (U : I → E ≃ₗᵢ[𝕜] E) [CompleteSpace E] :
    CompleteSpace (contSub U) := (isClosed_contSub U).completeSpace_coe

/-- Covariance under an intertwining unitary. -/
theorem contSub_map {I : Type*} [TopologicalSpace I] {U V : I → E ≃ₗᵢ[𝕜] E}
    (r : E ≃ₗᵢ[𝕜] E) (h : ∀ i e, r (U i e) = V i (r e)) :
    (contSub U).map (r.toLinearEquiv : E →ₗ[𝕜] E) = contSub V := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (r.continuous.comp hx).congr fun i => h i x
  · intro hy
    refine ⟨r.symm y, ?_, r.apply_symm_apply _⟩
    exact (r.symm.continuous.comp hy).congr fun i => r.symm_apply_eq.mpr <| by
      rw [h, r.apply_symm_apply]

theorem contProj_covariant {I : Type*} [TopologicalSpace I] {U V : I → E ≃ₗᵢ[𝕜] E}
    [CompleteSpace E] (r : E ≃ₗᵢ[𝕜] E) (h : ∀ i e, r (U i e) = V i (r e)) (x : E) :
    r ((contSub U).starProjection x) = (contSub V).starProjection (r x) := by
  have e := contSub_map r h
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [← e]
    exact ⟨_, (contSub U).starProjection_apply_mem x, rfl⟩
  · rw [Submodule.mem_orthogonal', ← r.map_sub]
    intro y hy
    rw [← e] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    change inner 𝕜 (r _) (r z) = 0
    rw [r.inner_map_map, Submodule.starProjection_inner_eq_zero _ _ hz]

abbrev lineSub (v : A) := contSub (fun q : ℚ => T.act (q • v))

/-- All rational directions along which `f` has a continuous orbit form a rational subspace. -/
def goodDirs (f : E) : Submodule ℚ A where
  carrier := {v | f ∈ lineSub T v}
  zero_mem' := by simpa [lineSub, T.act_zero] using (continuous_const (X := ℚ) (y := f))
  smul_mem' c v hv := by
    exact ((mem_contSub _ _).mp hv |>.comp (continuous_id.mul (continuous_const (y := c)))).congr
      fun q => by simp [mul_smul]
  add_mem' {u v} hu hv := by
    change Continuous _ at hu hv ⊢
    rw [Metric.continuous_iff] at hu hv ⊢
    intro q ε hε
    obtain ⟨d₁,hd₁,h₁⟩ := hu q (ε/2) (half_pos hε)
    obtain ⟨d₂,hd₂,h₂⟩ := hv q (ε/2) (half_pos hε)
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
    intro p hp
    specialize h₁ p (lt_of_lt_of_le hp (min_le_left _ _))
    specialize h₂ p (lt_of_lt_of_le hp (min_le_right _ _))
    simp only [smul_add, T.act_add]
    calc
      _ ≤ dist (T.act (p • u) (T.act (p • v) f)) (T.act (p • u) (T.act (q • v) f)) +
          dist (T.act (p • u) (T.act (q • v) f)) (T.act (q • u) (T.act (q • v) f)) :=
        dist_triangle _ _ _
      _ < ε := by
        rw [(T.act (p • u)).dist_map, T.act_comm (p • u) (q • v),
          T.act_comm (q • u) (q • v), (T.act (q • v)).dist_map]
        linarith

@[simp] theorem mem_goodDirs {v : A} {x : E} : v ∈ goodDirs T x ↔ x ∈ lineSub T v := Iff.rfl

/-- Every direction in the given rational subspace has continuous orbit trajectory. -/
def allSub (K : Submodule ℚ A) : Submodule 𝕜 E := ⨅ w : K, lineSub T w.val

@[simp] theorem mem_allSub (K : Submodule ℚ A) (x : E) : x ∈ allSub T K ↔ K ≤ goodDirs T x := by
  simp [allSub, SetLike.le_def]

instance (K : Submodule ℚ A) [CompleteSpace E] : CompleteSpace (allSub T K) := by
  have h : IsClosed (allSub T K : Set E) := by
    simp only [allSub, Submodule.coe_iInf]
    exact isClosed_iInter (fun i : K => isClosed_contSub _)
  exact h.completeSpace_coe

theorem allSub_le_lineSub {K : Submodule ℚ A} {v : A} (hv : v ∈ K) :
    allSub T K ≤ lineSub T v := fun x hx => (mem_allSub T K x).mp hx hv

variable [CompleteSpace E]

theorem lineProj_comm_act (u v : A) (e : E) :
    T.act u ((lineSub T v).starProjection e) = (lineSub T v).starProjection (T.act u e) :=
  contProj_covariant (T.act u) (fun q => T.act_comm u (q • v)) e

theorem lineProj_maps_lineSub (u v : A) {e : E} (he : e ∈ lineSub T v) :
    (lineSub T u).starProjection e ∈ lineSub T v :=
  (((lineSub T u).starProjection.continuous).comp he).congr fun q =>
    (lineProj_comm_act T (q • v) u e).symm

theorem lineProj_maps_linePerp (u v : A) {e : E} (he : e ∈ (lineSub T v)ᗮ) :
    (lineSub T u).starProjection e ∈ (lineSub T v)ᗮ := by
  rw [Submodule.mem_orthogonal'] at he ⊢
  intro x hx
  rw [Submodule.inner_starProjection_left_eq_right, he _ (lineProj_maps_lineSub T u v hx)]

theorem lineProj_comm (u v : A) (e : E) :
    (lineSub T u).starProjection ((lineSub T v).starProjection e) =
    (lineSub T v).starProjection ((lineSub T u).starProjection e) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact lineProj_maps_lineSub T v u ((lineSub T u).starProjection_apply_mem e)
  · rw [← map_sub]
    exact lineProj_maps_linePerp T v u (Submodule.sub_starProjection_mem_orthogonal e)


/-- Equality of the lengths (and isometric transport) of directional projections needs only
an individual intertwiner, not an action law for the collection of rotations. -/
theorem lineProj_intertwine (u v : A) (r : E ≃ₗᵢ[𝕜] E)
    (hr : ∀ (q : ℚ) e, r (T.act (q • u) e) = T.act (q • v) (r e)) (x : E) :
    r ((lineSub T u).starProjection x) = (lineSub T v).starProjection (r x) :=
  contProj_covariant r hr x

theorem allSub_of_spanning {K : Submodule ℚ A} {ι : Type*} {w : ι → A} {s : Finset ι}
    (hspan : K ≤ Submodule.span ℚ (w '' (s : Set ι))) {x : E}
    (hx : ∀ i ∈ s, x ∈ lineSub T (w i)) : x ∈ allSub T K := by
  rw [mem_allSub]
  refine hspan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact hx i hi

section MetricDirection
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℚ B]
variable (S : Trans B 𝕜 E)

/-- Strong continuity of a vector follows from continuity on one rational line if its
translation discrepancy is radial and all short displacements are sums of equal chords. -/
theorem continuous_of_radial_chords {g : E} {e : B} (he : ‖e‖ = 1)
    (hline : g ∈ lineSub S e)
    (hrad : ∀ z w : B, ‖z‖ = ‖w‖ → dist (S.act z g) g = dist (S.act w g) g)
    (hc : ∀ (a : ℚ), 0 < a → ∀ z : B, ‖z‖ ≤ 2 * (a : ℝ) →
      ∃ w w' : B, z = w+w' ∧ ‖w‖ = (a : ℝ) ∧ ‖w'‖ = (a : ℝ)) :
    Continuous (fun a : B => S.act a g) := by
  change Continuous _ at hline
  rw [Metric.continuous_iff] at hline ⊢
  intro x ε hε
  obtain ⟨b,hb,hline'⟩ := hline 0 (ε/2) (half_pos hε)
  obtain ⟨a, ha, hab⟩ := exists_rat_btwn hb
  have har : 0 < a := by exact_mod_cast ha
  have han : ‖a‖ = (a : ℝ) := by rw [← Rat.norm_cast_real, Real.norm_of_nonneg ha.le]
  have he' : ‖a • e‖ = (a : ℝ) := by simp [norm_smul, he, han]
  have hls := hline' a <| by simpa [dist_eq_norm, han] using hab
  simp [S.act_zero] at hls
  refine ⟨(a : ℝ), ha, ?_⟩
  intro y hy
  have hyr : ‖y-x‖ ≤ 2 * (a : ℝ) := by rw [dist_eq_norm] at hy; linarith
  obtain ⟨w,w',hadd,hw,hw'⟩ := hc a har (y-x) hyr
  have hsum : y = x + (w+w') := by rw [← hadd]; abel
  have hd := dist_triangle (S.act w (S.act w' g)) (S.act w g) g
  rw [(S.act w).dist_map, hrad w' (a • e) (hw'.trans he'.symm),
      hrad w (a • e) (hw.trans he'.symm)] at hd
  rw [hsum, S.act_add, (S.act x).dist_map, S.act_add]
  linarith

/-- The projection common to all nonzero lines is radial under intertwiners fixing `f`,
and gives the desired continuous-plus-wild splitting. -/
theorem split_of_lineProj_common {f : E} {e : B} (he : ‖e‖ = 1)
    (hrot : ∀ z w : B, ‖z‖ = ‖w‖ → ∃ r : E ≃ₗᵢ[𝕜] E, r f=f ∧
      ∀ (q : ℚ) x, r (S.act (q • z) x) = S.act (q • w) (r x))
    (hc : ∀ (a : ℚ), 0 < a → ∀ z : B, ‖z‖ ≤ 2 * (a : ℝ) →
      ∃ w w' : B, z = w+w' ∧ ‖w‖ = (a : ℝ) ∧ ‖w'‖ = (a : ℝ))
    (hp : ∀ z : B, z ≠ 0 → (lineSub S z).starProjection f = (lineSub S e).starProjection f) :
    ∃ (g b : E), f=g+b ∧ Continuous (fun x : B => S.act x g) ∧
      (∀ z : B, z ≠ 0 → b ∈ (lineSub S z)ᗮ) ∧
      (∀ z : B, z ≠ 0 → g = (lineSub S z).starProjection f) := by
  let g := (lineSub S e).starProjection f
  refine ⟨g,f-g, by abel, ?_, ?_, fun z hz => (hp z hz).symm⟩
  · apply continuous_of_radial_chords S he ((lineSub S e).starProjection_apply_mem _) _ hc
    intro z w hzw
    by_cases hz : z = 0
    · have hw : w = 0 := norm_eq_zero.mp (by simpa [hz] using hzw.symm)
      simp [hz,hw]
    have hw : w ≠ 0 := by rintro rfl; exact hz (norm_eq_zero.mp (by simpa using hzw))
    obtain ⟨r, hrf, hr⟩ := hrot z w hzw
    have hg : r g = g := calc
      r g = r ((lineSub S z).starProjection f) := congrArg r (hp z hz).symm
      _ = (lineSub S w).starProjection (r f) := lineProj_intertwine S z w r hr f
      _ = g := by rw [hrf, hp w hw]

    have htg : r (S.act z g) = S.act w g := by simpa [hg] using hr 1 g
    rw [← (r.dist_map (S.act z g) g), htg, hg]
  · intro z hz
    rw [show g=(lineSub S z).starProjection f from (hp z hz).symm]
    exact Submodule.sub_starProjection_mem_orthogonal f


/-- Finite-slice general position on the sphere of radius `‖v‖`. -/
def largeFrames (v : B) (K : Submodule ℚ B) : Prop :=
  ∃ d : ℕ, ∀ N : ℕ, ∃ s : Finset B, N ≤ s.card ∧ (∀ w ∈ s, w ∈ K ∧ ‖w‖ = ‖v‖) ∧
    ∀ t ⊆ s, d < t.card → K ≤ Submodule.span ℚ (t : Set B)

/-- Radially symmetric vectors have the same projection along all directions of a general-
position slice. Uses a flag estimate, not Bochner's theorem. -/
theorem lineProj_eq_allSub_of_largeFrames {f : E} {v : B} {K : Submodule ℚ B}
    (hv : v ∈ K) (h : largeFrames v K)
    (hrot : ∀ z w : B, ‖z‖ = ‖w‖ → ∃ r : E ≃ₗᵢ[𝕜] E, r f=f ∧
      ∀ (q : ℚ) x, r (S.act (q • z) x) = S.act (q • w) (r x)) :
    (lineSub S v).starProjection f = (allSub S K).starProjection f := by
  obtain ⟨d,hd⟩ := h
  apply HN.projection_eq_of_many_flags (lineSub S) (lineProj_comm S) d _ _
    (allSub_le_lineSub S hv) f
  intro N
  obtain ⟨s,hcard,hmem,hspan⟩ := hd N
  refine ⟨s,hcard,fun w hw => allSub_le_lineSub S (hmem w hw).1, ?_, ?_⟩
  · intro w hw
    obtain ⟨r,hrf,hr⟩ := hrot v w (hmem w hw).2.symm
    have hmap := lineProj_intertwine S v w r hr f
    rw [hrf] at hmap
    rw [← hmap, r.norm_map]
  · intro t ht hd y hy
    exact (mem_allSub S K y).mpr <| (hspan t ht hd).trans <|
      Submodule.span_le.mpr (fun w hw => hy w hw)

/-- All inputs other than the individual geometric rotation realizations, small chord
decompositions, and general position of finite rational slices are abstracted away. -/
theorem split_of_largeFrames {f : E} {e : B} (he : ‖e‖ = 1)
    (hrot : ∀ z w : B, ‖z‖ = ‖w‖ → ∃ r : E ≃ₗᵢ[𝕜] E, r f=f ∧
      ∀ (q : ℚ) x, r (S.act (q • z) x) = S.act (q • w) (r x))
    (hc : ∀ (a : ℚ), 0 < a → ∀ z : B, ‖z‖ ≤ 2 * (a : ℝ) →
      ∃ w w' : B, z = w+w' ∧ ‖w‖ = (a : ℝ) ∧ ‖w'‖ = (a : ℝ))
    (hspan : ∀ z : B, z ≠ 0 → ∃ K : Submodule ℚ B,
      e ∈ K ∧ z ∈ K ∧ largeFrames e K ∧ largeFrames z K) :
    ∃ (g b : E), f=g+b ∧ Continuous (fun x : B => S.act x g) ∧
      (∀ z : B, z ≠ 0 → b ∈ (lineSub S z)ᗮ) ∧
      (∀ z : B, z ≠ 0 → g = (lineSub S z).starProjection f) := by
  refine split_of_lineProj_common S he hrot hc ?_
  intro z hz
  obtain ⟨K,heK,hzK,he',hz'⟩ := hspan z hz
  rw [lineProj_eq_allSub_of_largeFrames S hzK hz' hrot,
      lineProj_eq_allSub_of_largeFrames S heK he' hrot]

end MetricDirection
end HN.LineContinuity

#print axioms HN.LineContinuity.split_of_largeFrames
