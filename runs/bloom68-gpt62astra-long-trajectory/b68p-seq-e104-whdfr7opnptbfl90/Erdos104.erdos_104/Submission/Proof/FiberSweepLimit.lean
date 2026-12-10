import Submission.Proof.FiberSweepFold

/-! Compactness of monotone-horizontal strands. A vertical height is a graph,
rather than an arbitrary connected piece of the zero set. Its limit is STILL
a graph: two non-root height gates and the intermediate value theorem prevent
oscillation. No continuity of the sorted roots of a multiple fiber is needed. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false

/-- If a graph starts between two zero-free horizontal levels, it cannot
leave them over a connected horizontal interval. -/
theorem between_gates (v : ℝ → ℝ) (cv : Continuous v) {I : Set ℝ} (ci : IsPreconnected I)
    {s : ℝ} (hs : s ∈ I) {a b : ℝ} (inside : v s ∈ Ioo a b)
    (gate : ∀ u ∈ I, v u ≠ a ∧ v u ≠ b) : ∀ u ∈ I, v u ∈ Ioo a b := by
  intro u hu; constructor
  · by_contra! bad
    obtain ⟨w,hw,e⟩ := ci.intermediate_value hu hs cv.continuousOn ⟨bad,inside.1.le⟩
    exact (gate w hw).1 e
  · by_contra! bad
    obtain ⟨w,hw,e⟩ := ci.intermediate_value hs hu cv.continuousOn ⟨inside.2.le,bad⟩
    exact (gate w hw).2 e

/-- An arbitrary pointed limit of bounded strands of zeros. The parameter
`b` may contain both moving endpoints and both base coordinates. `u` is the
normalized horizontal parameter (it can be clamped to an interval outside
its endpoints). No bound on the number or separation of the fiber roots is
used: only finiteness of the SPECIAL fiber. Joint convergence permits testing
all the paths at one *common* vertical gate, even as the endpoints move. -/
theorem strand_limit {A B : Type*} [TopologicalSpace B] (l : Ultrafilter A)
    (base : A → B) {b : B} (lim : Tendsto base l (𝓝 b)) (F : B × (ℝ × ℝ) → ℝ) (cf : Continuous F)
    (finite : ∀ u : ℝ, {v : ℝ | F (b,u,v)=0}.Finite) (v : A → ℝ → ℝ) (cv : ∀ i, Continuous (v i))
    {R : ℝ} (bound : ∀ i u, v i u ∈ Icc (-R) R) (root : ∀ i u, F (base i,u,v i u)=0) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ u, F (b,u,h u)=0) ∧
      ∀ (u : ℝ) (y : A → ℝ), Tendsto y l (𝓝 u) → Tendsto (fun i => v i (y i)) l (𝓝 (h u)) := by
  have exists_lim (u : ℝ) : ∃ H ∈ Icc (-R) R, Tendsto (fun i => v i u) l (𝓝 H) := by
    apply isCompact_Icc.ultrafilter_le_nhds (l.map (fun i => v i u))
    apply le_principal_iff.mpr
    change ∀ᶠ i in (l : Filter A), v i u ∈ Icc (-R) R
    exact Eventually.of_forall fun i => bound i u
  choose h _ tend using exists_lim
  have boxes (u ε : ℝ) (he : 0<ε) : ∃ a ∈ Ioo (h u-ε) (h u), ∃ c ∈ Ioo (h u) (h u+ε),
      ∃ ρ>0, ∀ᶠ i in (l : Filter A), ∀ w ∈ Ioo (u-ρ) (u+ρ), v i w ∈ Ioo a c := by
    obtain ⟨a,ha,na⟩ := (Ioo_infinite (sub_lt_self (h u) he)).exists_notMem_finite (finite u)
    obtain ⟨c,hc,nc⟩ := (Ioo_infinite (lt_add_of_pos_right (h u) he)).exists_notMem_finite (finite u)
    have gates : ∀ᶠ z : B × ℝ in 𝓝 (b,u), F (z.1,z.2,a)≠0 ∧ F (z.1,z.2,c)≠0 := by
      have co (r : ℝ) : Continuous (fun z : B × ℝ => F (z.1,z.2,r)) := cf.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact ((co a).continuousAt.eventually_ne (x := (b,u)) (show F (b,u,a)≠0 from na)).and ((co c).continuousAt.eventually_ne (x := (b,u)) (show F (b,u,c)≠0 from nc))
    obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp gates
    obtain ⟨ρ,hρ,inc⟩ := radius hV
    refine ⟨a,ha,c,hc,ρ,hρ,?_⟩
    filter_upwards [lim hU,tend u (Ioo_mem_nhds ha.2 hc.1)] with i hbi hi
    apply between_gates _ (cv i) isPreconnected_Ioo (s := u) (by exact ⟨sub_lt_self _ hρ,lt_add_of_pos_right _ hρ⟩) hi
    intro w hw; have good := @sub (base i,w) ⟨hbi,inc (Ioo_subset_Icc_self hw)⟩
    exact ⟨fun e => good.1 (e ▸ root i w), fun e => good.2 (e ▸ root i w)⟩
  have joint (u : ℝ) (y : A → ℝ) (hy : Tendsto y l (𝓝 u)) : Tendsto (fun i => v i (y i)) l (𝓝 (h u)) := by
    apply Metric.tendsto_nhds.mpr; intro ε he
    obtain ⟨a,ha,c,hc,ρ,hr,box⟩ := boxes u ε he
    filter_upwards [box,hy (Ioo_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr))] with i hi hi'
    rw [Real.dist_eq,abs_lt]; have := hi (y i) hi'; constructor <;> linarith [this.1,this.2,ha.1,hc.2]
  refine ⟨h,continuous_iff_continuousAt.mpr (fun u => ?_),fun u => ?_,joint⟩
  · apply Metric.continuousAt_iff.mpr; intro ε he
    obtain ⟨a,ha,c,hc,ρ,hr,box⟩ := boxes u ε he; refine ⟨ρ,hr,?_⟩; intro w hw
    rw [Real.dist_eq,abs_lt] at hw ⊢
    have mem : h w ∈ Icc a c := isClosed_Icc.mem_of_tendsto (tend w)
      (box.mono fun i hi => Ioo_subset_Icc_self (hi w ⟨by linarith [hw.1],by linarith [hw.2]⟩))
    constructor <;> linarith [mem.1,mem.2,ha.1,hc.2]
  · exact tendsto_nhds_unique_of_eventuallyEq (cf.continuousAt.tendsto.comp (lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tend u)))) tendsto_const_nhds
      (Eventually.of_forall (root · u))

end
end Research104.FiberSweep.Polar
