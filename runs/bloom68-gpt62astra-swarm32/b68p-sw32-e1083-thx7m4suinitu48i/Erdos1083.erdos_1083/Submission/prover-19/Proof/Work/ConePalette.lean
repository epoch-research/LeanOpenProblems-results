import FormalConjecturesUtil

/-! .                                                                                       

                                                                                                 
                                                                                             
                                                                                               
                                                                            
-/

namespace Erdos1083.ConePalette

open Filter Module
open scoped RealInnerProductSpace Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F]

noncomputable def rows {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : ι → Z →ₗ[ℝ] ℝ) (J : Finset ι) : Z →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi fun i => f i.1

@[simp] theorem rows_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (f : ι → Z →ₗ[ℝ] ℝ) (J : Finset ι) (v : Z) (i : J) : rows f J v i = f i.1 v := rfl

/-- .                                                                  -/
noncomputable def facePlane (f : ι → E →ₗ[ℝ] ℝ) (g : ι → F →ₗ[ℝ] ℝ) (J : Finset ι) :
    Submodule ℝ F := (rows g J).kerᗮ ⊓ Submodule.comap (rows g J) (rows f J).range

omit [FiniteDimensional ℝ F] in
/-- .                                                                                           
                                                                                            -/
theorem finrank_facePlane (f : ι → E →ₗ[ℝ] ℝ) (g : ι → F →ₗ[ℝ] ℝ) (J : Finset ι) :
    finrank ℝ (facePlane f g J) ≤ finrank ℝ E := by
  let W := facePlane f g J
  let L : W →ₗ[ℝ] (rows f J).range :=
    ((rows g J).comp W.subtype).codRestrict _ fun z => z.2.2
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hzero : rows g J (z : F) = 0 := congrArg Subtype.val hz
    have horth := ((rows g J).ker.mem_orthogonal _).mp z.2.1 (z:F) hzero
    apply Subtype.ext
    simpa using horth
  exact (LinearMap.finrank_le_finrank_of_injective hL).trans (rows f J).finrank_range_le

omit [FiniteDimensional ℝ E] in
/-- .                                                                                             -/
theorem exists_face_projection [Fintype ι] (f : ι → E →ₗ[ℝ] ℝ) (g : ι → F →ₗ[ℝ] ℝ)
    (hneg : ∀ u v, (∀ i, 0 ≤ f i u + g i v) → ‖u‖ ≤ ‖v‖)
    {u : E} {v : F} (hv : ∀ i, 0 ≤ f i u + g i v) :
    ∃ J : Finset ι, ‖u‖ ≤ ‖(facePlane f g J).orthogonalProjectionOnto v‖ := by
  classical
  let s := {w : F | ∀ i, 0 ≤ f i u + g i w}
  have hs : IsClosed s := by
    dsimp only [s]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_const.add (g i).continuous_of_finiteDimensional)
  have hc : Convex ℝ s := by
    intro a ha b hb t r ht hr hsum i
    have hh : f i u = t * f i u + r * f i u := by linear_combination -(f i u)*hsum
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [mul_nonneg ht (ha i), mul_nonneg hr (hb i)]
  let := FiniteDimensional.complete ℝ F
  obtain ⟨w,hw,hmin⟩ := exists_norm_eq_iInf_of_complete_convex (K:=s) ⟨v,hv⟩ hs.isComplete hc 0
  have hvar : ∀ w' ∈ s, 0 ≤ ⟪w,w' - w⟫ := by
    intro w' hw'
    simpa using (norm_eq_iInf_iff_real_inner_le_zero hc hw).mp hmin w' hw'
  let J := Finset.univ.filter fun i => f i u + g i w = 0
  have memJ (i : ι) : i ∈ J ↔ f i u + g i w = 0 := by simp [J]
  have right_nonneg (z : F) (hz : z ∈ (rows g J).ker) : 0 ≤ ⟪w,z⟫ := by
    have hpert : ∀ᶠ t : ℝ in 𝓝 0, w + t • z ∈ s := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ J
      · have hzi : g i z = 0 := congrFun hz ⟨i,hi⟩
        exact .of_forall fun t => by simp [hzi, (hw i)]
      · have hpos : 0 < f i u + g i w := lt_of_le_of_ne (hw i) (Ne.symm (mt (memJ i).mpr hi))
        have ht : Tendsto (fun t : ℝ => f i u + g i w + t * g i z) (𝓝 0) (𝓝 (f i u + g i w)) := by
          have hh : Continuous (fun t : ℝ => f i u + g i w + t * g i z) := by fun_prop
          simpa using hh.continuousAt.tendsto (x:=(0:ℝ))
        filter_upwards [ht.eventually (lt_mem_nhds hpos)] with t ht'
        simpa [add_assoc] using ht'.le
    obtain ⟨ε,hε,hmem⟩ := Metric.eventually_nhds_iff.mp hpert
    have ht : 0 < ε / 2 := by positivity
    have hvz := hvar (w + (ε/2) • z) (hmem (y:=ε/2) (by simpa [Real.dist_eq,abs_of_pos hε] using (half_lt_self hε)))
    simpa [real_inner_smul_right, ht] using hvz
  have hwperp : w ∈ (rows g J).kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have h1 := right_nonneg z hz
    have h2 := right_nonneg (-z) ((rows g J).ker.neg_mem hz)
    simp only [inner_neg_right] at h2
    linarith
  have hwface : w ∈ facePlane f g J := by
    refine ⟨hwperp, ⟨-u, ?_⟩⟩
    ext i
    simp only [rows_apply,map_neg]
    linarith [(memJ i).mp i.2]
  refine ⟨J,(hneg u w hw).trans ?_⟩
  by_cases hn : w = 0
  · simp [hn]
  have hdot := hvar v hv
  simp only [inner_sub_right, real_inner_self_eq_norm_sq] at hdot
  have hCS := real_inner_le_norm (⟨w, hwface⟩ : facePlane f g J)
    ((facePlane f g J).orthogonalProjectionOnto v)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hCS
  have hnpos := norm_pos_iff.mpr hn
  change ⟪w,v⟫ ≤ ‖w‖ * _ at hCS
  nlinarith

/-- .                                                                  -/
theorem exists_overplane (K : Submodule ℝ F) {a : ℕ}
    (ha : finrank ℝ K ≤ a) (hA : a ≤ finrank ℝ F) :
    ∃ L : Submodule ℝ F, K ≤ L ∧ finrank ℝ L = a := by
  induction a, ha using Nat.le_induction with
  | base => exact ⟨K,le_rfl,rfl⟩
  | succ b _ ih =>
    obtain ⟨L,hKL,hb⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := L.exists_of_finrank_lt (by omega)
    have hn : v ∉ L := by simpa using hv 1 one_ne_zero
    exact ⟨_,hKL.trans (le_sup_left (b:=ℝ ∙ v)), by rw [Submodule.finrank_sup_span_singleton hn,hb]⟩

/-- .                                                                                       -/
theorem exists_plane_list [Fintype ι] (f : ι → E →ₗ[ℝ] ℝ) (g : ι → F →ₗ[ℝ] ℝ)
    (hd : finrank ℝ E ≤ finrank ℝ F)
    (hneg : ∀ u v, (∀ i, 0 ≤ f i u + g i v) → ‖u‖ ≤ ‖v‖) :
    ∃ L : Finset ι → Submodule ℝ F, (∀ J, finrank ℝ (L J) = finrank ℝ E) ∧
      ∀ u v, (∀ i, 0 ≤ f i u + g i v) → ∃ J, ‖u‖ ≤ ‖(L J).orthogonalProjectionOnto v‖ := by
  classical
  choose L hL hr using fun J => exists_overplane (facePlane f g J) (finrank_facePlane f g J) hd
  refine ⟨L,hr,fun u v hv => ?_⟩
  obtain ⟨J,hJ⟩ := exists_face_projection f g hneg hv
  refine ⟨J,hJ.trans ?_⟩
  rw [← Submodule.orthogonalProjectionOnto_starProjection_of_le (hL J) v]
  exact (facePlane f g J).norm_orthogonalProjectionOnto_apply_le _

end Erdos1083.ConePalette
