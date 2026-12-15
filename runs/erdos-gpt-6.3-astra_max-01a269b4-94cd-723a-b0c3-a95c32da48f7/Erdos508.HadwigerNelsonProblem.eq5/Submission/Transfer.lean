import Submission.Means
import Submission.FieldRotations

/-!
# Transferring averaged representations

Only equality of the Gram matrices is needed to transfer convergence of
the convex averages to the original Hilbert space. The limiting map has
values in the same closed convex set as the original map, and extends
from the algebraic points to the plane.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace HN.Harm

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma gram_dist {ι : Type*} {f : ι → V} {g : ι → W}
    (h : ∀ i j, ⟪g i,g j⟫ = ⟪f i,f j⟫) (i j : ι) : dist (g i) (g j) = dist (f i) (f j) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm_sub,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,h]

private lemma mix_gram {f : A → V} {g : A → W} (h : ∀ z w, ⟪g z,g w⟫ = ⟪f z,f w⟫)
    (p q : Mix) (z w : A) :
    ⟪p.avg (fun t => g (z+t)),q.avg (fun t => g (w+t))⟫ =
      ⟪p.avg (fun t => f (z+t)),q.avg (fun t => f (w+t))⟫ := by
  simp only [Mix.avg,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]

variable [CompleteSpace W]

private lemma extend_plane {D : Set W} (hd : IsClosed D) {G : A → W} (hc : UniformContinuous G)
    (hm : ∀ z, G z ∈ D) (ho : ∀ z w, ‖z-w‖ = 1 → ⟪G z,G w⟫ = 0) :
    ∃ g : ℂ → W, Continuous g ∧ (∀ x, g x ∈ D) ∧
      ∀ x u : ℂ, ‖u‖ = 1 → ⟪g x,g (x+u)⟫ = 0 := by
  have hi : IsUniformInducing (fun z : A => (z : ℂ)) := isUniformInducing_val _
  let g := (hi.isDenseInducing denseA).extend G
  have he : ∀ z : A, g z = G z := uniformly_extend_of_ind hi denseA hc
  have hg : Continuous g := (uniformContinuous_uniformly_extend hi denseA hc).continuous
  have unitA (x : ℂ) (u : A) (hu : ‖u‖ = 1) : ⟪g x,g (x+u)⟫ = 0 := by
    refine denseA.induction_on (p := fun x => ⟪g x,g (x+u)⟫ = 0) x
      (isClosed_eq (hg.inner (hg.comp (continuous_id.add continuous_const))) continuous_const) ?_
    intro z
    have hzu : ‖z - (z+u)‖ = 1 := by simpa using hu
    simpa only [← he,IntermediateField.coe_add] using ho z (z+u) hzu
  refine ⟨g,hg,fun x => ?_,fun x u hu => ?_⟩
  · exact denseA.induction_on (p := fun x => g x ∈ D) x (hd.preimage hg)
      (fun z => (he z).symm ▸ hm z)
  · obtain ⟨a,ha,ht⟩ := dense_unitA u hu
    have hv := (hg.tendsto (x+u)).comp (tendsto_const_nhds.add ht)
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inner hv)
      tendsto_const_nhds (.of_forall fun n => unitA x _ (ha n))

/-- Transfer convergence and the unit-distance equation to an arbitrary
real Hilbert realization of the same kernel. -/
theorem transfer {f : A → V} {g : A → W} (h : ∀ z w, ⟪g z,g w⟫ = ⟪f z,f w⟫)
    {D : Set W} (hd : IsClosed D) (hv : Convex ℝ D) (hm : ∀ z, g z ∈ D)
    {m : ℕ → Mix} {F : A → V} (hc : UniformContinuous F)
    (ht : ∀ z, Tendsto (fun n => (m n).avg fun t => f (z+t)) atTop (𝓝 (F z)))
    (ho : ∀ z w, ‖z-w‖ = 1 → ⟪F z,F w⟫ = 0) :
    ∃ G : ℂ → W, Continuous G ∧ (∀ x, G x ∈ D) ∧
      ∀ x u : ℂ, ‖u‖ = 1 → ⟪G x,G (x+u)⟫ = 0 := by
  let p (z : A) (n : ℕ) := (m n).avg fun t => g (z+t)
  have hca (z : A) : CauchySeq (p z) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ht z).cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [gram_dist (g := p z) (f := fun k => (m k).avg fun t => f (z+t))
      (fun i j => mix_gram h (m i) (m j) z z)]
    exact hN i hi j hj
  choose G hG using fun z => cauchySeq_tendsto_of_complete (hca z)
  have he (z w : A) : ⟪G z,G w⟫ = ⟪F z,F w⟫ :=
    tendsto_nhds_unique_of_eventuallyEq ((hG z).inner (hG w)) ((ht z).inner (ht w))
      (.of_forall fun n => mix_gram h (m n) (m n) z w)
  refine extend_plane hd (G := G) (Metric.uniformContinuous_iff.mpr ?_) ?_
    (fun z w hzw => (he z w).trans (ho z w hzw))
  · intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuous_iff.mp hc ε hε
    exact ⟨δ,hδ,fun z w hzw => (gram_dist he z w).trans_lt (hδ' hzw)⟩
  · intro z
    refine hd.mem_of_tendsto (hG z) (.of_forall fun n => ?_)
    exact hv.sum_mem (fun i _ => (m n).nonneg i) (m n).total (fun _ _ => hm _)

end HN.Harm
