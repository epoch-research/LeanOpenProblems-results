import Mathlib

/-! # Separators for a small connected component of a closed pair overlap -/

namespace HN.Barrier10
open Set Topology Metric

/-- Enclose one component of a compact Hausdorff space in a clopen subset of any
open neighborhood of that entire component. The whole space need not be zero-dimensional. -/
theorem clopen_shrink {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {p : X} {U : Set X} (hU : IsOpen U) (hc : connectedComponent p ⊆ U) :
    ∃ B : Set X, IsClopen B ∧ p ∈ B ∧ B ⊆ U := by
  classical
  let I := {s : Set X // IsClopen s ∧ p ∈ s}
  have hh : Uᶜ ∩ (⋂ i : I, i.val) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen p]
    exact (disjoint_compl_left_iff_subset.mpr hc).inter_eq
  obtain ⟨J,hJ⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : I ↦ i.val) (fun i ↦ i.property.1.isClosed) hh
  exact ⟨_, isClopen_biInter_finset (s := J) (fun i _ ↦ i.property.1),
    mem_iInter₂.mpr (fun i _ ↦ i.property.2),
    disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hJ)⟩

/-- If the component of the compact overlap `K` at `p` stays inside `U`, its
trace there can be protected by an open barrier. Handles the case `p ∉ K` too. -/
theorem open_barrier {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {p : X} {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hp : p ∈ U)
    (hc : connectedComponentIn K p ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ closure V ⊆ U ∧ Disjoint (frontier V) K := by
  classical
  by_cases hk : p ∈ K
  · let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hc' : connectedComponent (⟨p,hk⟩ : K) ⊆ Subtype.val ⁻¹' U := by
      intro x hx
      apply hc
      exact (connectedComponentIn_eq_image hk).symm ▸ mem_image_of_mem Subtype.val hx
    obtain ⟨B,hB,hpB,hBU⟩ := clopen_shrink (hU.preimage continuous_subtype_val) hc'
    let A : Set X := Subtype.val '' B
    let D : Set X := Subtype.val '' Bᶜ
    have hA : IsClosed A := (hB.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hD : IsClosed D := (hB.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hsub : A ⊆ U ∩ Dᶜ := by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨hBU hu, ?_⟩
      rintro ⟨v,hv,h⟩
      exact hv (Subtype.ext h ▸ hu)
    obtain ⟨V,hV,hAV,hcl⟩ := normal_exists_closure_subset hA (hU.inter hD.isOpen_compl) hsub
    refine ⟨V,hV,hAV ⟨⟨p,hk⟩,hpB,rfl⟩,hcl.trans inter_subset_left,?_⟩
    rw [Set.disjoint_left]
    intro x hx hxK
    by_cases hxB : (⟨x,hxK⟩ : K) ∈ B
    · exact hx.2 (hV.interior_eq.symm ▸ hAV ⟨_,hxB,rfl⟩)
    · exact (hcl hx.1).2 ⟨⟨x,hxK⟩,hxB,rfl⟩
  · obtain ⟨V,hV,hpV,hcl⟩ := normal_exists_closure_subset (isClosed_singleton (X := X))
      (hU.inter hK.isClosed.isOpen_compl) (singleton_subset_iff.mpr ⟨hp,hk⟩)
    exact ⟨V,hV,hpV (mem_singleton p),hcl.trans inter_subset_left,
      Set.disjoint_left.mpr (fun _ hx h ↦ (hcl hx.1).2 h)⟩

/-- Uniform protection: a compact carrier missing `A ∩ B` misses the intersection
of all sufficiently small thickenings of the two closed supports. -/
theorem no_cap_near {X : Type*} [PseudoMetricSpace X]
    {C A B : Set X} (hC : IsCompact C) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint C (A ∩ B)) :
    ∃ δ > 0, ∀ x ∈ C, x ∈ thickening δ A → x ∈ thickening δ B → False := by
  classical
  let V : Bool → Set X := fun b ↦ if b then Aᶜ else Bᶜ
  have ho (b : Bool) : IsOpen (V b) := by cases b <;> simp [V,hA.isOpen_compl,hB.isOpen_compl]
  have hsub : C ⊆ ⋃ b, V b := by
    intro x hx
    by_cases ha : x ∈ A
    · exact mem_iUnion.mpr ⟨false, show x ∈ Bᶜ from fun hb ↦ disjoint_left.mp hd hx ⟨ha,hb⟩⟩
    · exact mem_iUnion.mpr ⟨true,ha⟩
  obtain ⟨δ,hδ,hl⟩ := lebesgue_number_lemma_of_metric (c := V) hC ho hsub
  refine ⟨δ,hδ,fun x hx ha hb ↦ ?_⟩
  obtain ⟨a,ha',hxa⟩ := Metric.mem_thickening_iff.mp ha
  obtain ⟨b,hb',hxb⟩ := Metric.mem_thickening_iff.mp hb
  rcases hl x hx with ⟨_|_,h⟩
  · exact (show b ∉ B from h <| Metric.mem_ball.mpr (by simpa only [dist_comm b x] using hxb)) hb'
  · exact (show a ∉ A from h <| Metric.mem_ball.mpr (by simpa only [dist_comm a x] using hxa)) ha'

/-- Common input to a local forest retraction: non-arm pairs at a point have arbitrarily
small neighborhoods whose frontiers are simultaneously protected against both tags. -/
theorem pair_barrier {X : Type*} [MetricSpace X] [CompactSpace X]
    {p : X} {A B U : Set X} (hA : IsClosed A) (hB : IsClosed B) (hU : IsOpen U) (hp : p ∈ U)
    (hc : (connectedComponentIn (A ∩ B) p).Subsingleton) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ closure V ⊆ U ∧ Disjoint (frontier V) (A ∩ B) ∧
      ∃ δ > 0, ∀ x ∈ frontier V, x ∈ thickening δ A → x ∈ thickening δ B → False := by
  have hw : connectedComponentIn (A ∩ B) p ⊆ U := by
    intro x hx
    by_cases h : p ∈ A ∩ B
    · exact hc hx (mem_connectedComponentIn h) ▸ hp
    · simp [connectedComponentIn,h] at hx
  obtain ⟨V,hV,hpV,hVU,hd⟩ := open_barrier (hA.inter hB).isCompact hU hp hw
  exact ⟨V,hV,hpV,hVU,hd,no_cap_near isClosed_frontier.isCompact hA hB hd⟩

end HN.Barrier10
#print axioms HN.Barrier10.pair_barrier
