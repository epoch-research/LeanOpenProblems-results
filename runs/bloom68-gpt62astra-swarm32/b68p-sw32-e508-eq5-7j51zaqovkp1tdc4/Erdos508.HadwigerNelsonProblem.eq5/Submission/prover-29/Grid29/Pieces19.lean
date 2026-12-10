import Mathlib

open Set TopologicalSpace Metric
open scoped Topology Function

namespace Arms19

variable {E : Type*} [NormedAddCommGroup E]

/-- If an open set avoids a distance internally, its points even avoid the closure at that distance. -/
theorem open_avoid_closure {O : Set E} {r : ℝ} (ho : IsOpen O)
    (avoid : ∀ x ∈ O, ∀ y ∈ O, dist x y ≠ r) {x y : E} (hx : x ∈ O) (hy : y ∈ closure O) :
    dist x y ≠ r := by
  intro e
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨z,hz,hzy⟩ := Metric.mem_closure_iff.mp hy δ hδ
  have ha : x + (z - y) ∈ O := by
    apply hball
    rw [dist_comm] at hzy
    simpa [dist_eq_norm] using hzy
  apply avoid _ ha z hz
  rw [dist_eq_norm] at e ⊢
  convert e using 2; abel

/-- Every preconnected subset of the closure of an open distance-avoiding set has
pairwise distances at most the avoided radius. -/
theorem closure_dist_le_of_preconnected {O C : Set E} {r : ℝ} (hr : 0 < r) (ho : IsOpen O)
    (avoid : ∀ x ∈ O, ∀ y ∈ O, dist x y ≠ r) (hC : IsPreconnected C) (hs : C ⊆ closure O)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) : dist x y ≤ r := by
  by_contra! h
  let δ := min r (dist x y - r) / 2
  have hd : 0 < δ := half_pos (lt_min hr (sub_pos.mpr h))
  obtain ⟨z,hz,hdz⟩ := Metric.mem_closure_iff.mp (hs hx) δ hd
  have he : dist x z < r := by
    dsimp [δ] at hdz
    linarith [min_le_left r (dist x y - r)]
  have hf : r < dist y z := by
    have := dist_triangle_right x y z
    dsimp [δ] at hdz
    linarith [min_le_right r (dist x y - r)]
  obtain ⟨v,hv,hrv⟩ := hC.intermediate_value hx hy (f := fun q => dist q z)
    (continuous_id.dist continuous_const).continuousOn (show r ∈ Icc (dist x z) (dist y z) from ⟨he.le,hf.le⟩)
  exact open_avoid_closure ho avoid hz (hs hv) ((dist_comm _ _).trans hrv)

/-- In a compact Hausdorff space, every open neighborhood of a component contains a clopen neighborhood. -/
theorem clopen_around_component {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) {U : Set X} (hu : IsOpen U) (hcomp : connectedComponent x ⊆ U) :
    ∃ D : Set X, IsClopen D ∧ x ∈ D ∧ D ⊆ U := by
  classical
  let I := {s : Set X // IsClopen s ∧ x ∈ s}
  have dd : Uᶜ ∩ (⋂ s : I, s.1) = ∅ := by
    rw [← disjoint_iff_inter_eq_empty, disjoint_compl_left_iff_subset]
    simpa only [connectedComponent_eq_iInter_isClopen] using hcomp
  obtain ⟨t,ht⟩ := hu.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun s : I => s.1) (fun s => s.2.1.isClosed) dd
  exact ⟨⋂ s ∈ t, (s : Set X), isClopen_biInter_finset fun s _ => s.2.1,
    mem_iInter₂.mpr fun s _ => s.2.2,
    disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr ht)⟩

/-- A compact metric space of small components admits finite pairwise disjoint clopen
pieces of almost as small diameter. -/
theorem compact_small_clopen_partition {X : Type*} [MetricSpace X] [CompactSpace X] {r ε : ℝ}
    (hc : ∀ (x : X), ∀ y ∈ connectedComponent x, ∀ z ∈ connectedComponent x, dist y z ≤ r)
    (he : 0 < ε) : ∃ (n : ℕ) (D : Fin n → Clopens X),
      (∀ j, ∀ y ∈ D j, ∀ z ∈ D j, dist y z < r + ε) ∧
      (univ : Set X) ⊆ ⋃ j, (D j : Set X) ∧ Pairwise (Disjoint on D) := by
  classical
  have ex (x : X) : ∃ D : Set X, IsClopen D ∧ x ∈ D ∧ D ⊆ thickening (ε/2) (connectedComponent x) :=
    clopen_around_component x isOpen_thickening (self_subset_thickening (half_pos he) _)
  choose D hD hxD hsub using ex
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover D (fun x => (hD x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hxD x⟩)
  let V : Fin s.card → Clopens X := fun j => ⟨D (s.equivFin.symm j), hD _⟩
  have cov : (univ : Set X) ⊆ ⋃ j, (V j : Set X) := by
    intro x h
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs h)
    exact mem_iUnion.mpr ⟨s.equivFin ⟨y,hy⟩, by simpa [V] using hy'⟩
  obtain ⟨W,hle,heq,hd⟩ := Fintype.exists_disjointed_le V
  simp only [← SetLike.coe_set_eq, Clopens.coe_finset_sup, Finset.mem_univ, iUnion_true] at heq
  refine ⟨_,W,?_,heq ▸ cov,hd⟩
  intro j y hy z hz
  obtain ⟨a,ha,hay⟩ := mem_thickening_iff.mp (hsub (s.equivFin.symm j) (hle j hy))
  obtain ⟨b,hb,hbz⟩ := mem_thickening_iff.mp (hsub (s.equivFin.symm j) (hle j hz))
  linarith [dist_triangle y a z, dist_triangle a b z, hc (s.equivFin.symm j) a ha b hb, dist_comm b z]

end Arms19

namespace Arms19

open Set TopologicalSpace Metric
open scoped Topology Function

/-- A compact window in a closed color is covered by disjoint nonempty compact pieces
of diameter strictly less than the avoided radius plus `ε`. -/
theorem color_chart_pieces {E : Type*} [NormedAddCommGroup E] {O S : Set E} {r ε : ℝ}
    (hr : 0 < r) (he : 0 < ε) (ho : IsOpen O) (avoid : ∀ x ∈ O, ∀ y ∈ O, dist x y ≠ r)
    (hS : IsCompact S) (hSO : S ⊆ closure O) :
    ∃ (n : ℕ) (F : Fin n → Set E), (∀ j, IsCompact (F j) ∧ (F j).Nonempty ∧
      IsClopen ((Subtype.val : S → E) ⁻¹' F j) ∧ ∀ y ∈ F j, ∀ z ∈ F j, dist y z < r + ε) ∧
      (⋃ j, F j) = S ∧ Pairwise (Disjoint on F) := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hcomp (x : S) : IsPreconnected ((Subtype.val : S → E) '' connectedComponent x) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hsub (x : S) : (Subtype.val : S → E) '' connectedComponent x ⊆ closure O :=
    fun _ ⟨z, _, hz⟩ => hz ▸ hSO z.2
  obtain ⟨n,D,hs,hcov,hdis⟩ := compact_small_clopen_partition (X := S) (r := r) (ε := ε)
    (fun x y hy z hz => closure_dist_le_of_preconnected hr ho avoid (hcomp x) (hsub x)
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)) he
  let J : Finset (Fin n) := Finset.univ.filter fun i => ((D i : Set S)).Nonempty
  let W (i : Fin J.card) : Clopens S := D (J.equivFin.symm i)
  let F (i : Fin J.card) : Set E := Subtype.val '' (W i : Set S)
  refine ⟨_, F, fun j => ?_, ?_, ?_⟩
  · rcases Finset.mem_filter.mp (J.equivFin.symm j).2 with ⟨_, hx⟩
    have hx : (W j : Set S).Nonempty := hx
    refine ⟨(W j).isClosed.isCompact.image continuous_subtype_val, hx.image _, ?_, ?_⟩
    · simpa only [F, preimage_image_eq _ Subtype.val_injective] using (W j).isClopen
    · rintro y ⟨a,ha,rfl⟩ z ⟨b,hb,rfl⟩
      exact hs _ _ ha _ hb
  · ext z
    constructor
    · rintro h
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
      exact x.property
    · intro hz
      let x : S := ⟨z,hz⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (mem_univ x))
      let k : J := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hi⟩⟩⟩
      refine mem_iUnion.mpr ⟨J.equivFin k,x,?_,rfl⟩
      simpa [F,W,k] using hi
  · have hd : Pairwise (Disjoint on W) := hdis.comp_of_injective
      (Subtype.val_injective.comp J.equivFin.symm.injective)
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    have eq' : b = a := Subtype.val_injective eq
    exact (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hij))) ha (eq' ▸ hb)

end Arms19

namespace Arms19
open Set TopologicalSpace Metric

/-- If the component of `p` in a compact closed wall `F` is in the open window `U`,
one can isolate it by a compact subset and a positive buffer from the rest of the wall. -/
theorem wall_buffer {X : Type*} [MetricSpace X] {F U : Set X} {p : X}
    (hF : IsCompact F) (hp : p ∈ F) (hU : IsOpen U) (hc : connectedComponentIn F p ⊆ U) :
    ∃ (K : Set X) (δ : ℝ), IsCompact K ∧ 0 < δ ∧ p ∈ K ∧ K ⊆ F ∧
      IsClopen ((Subtype.val : F → X) ⁻¹' K) ∧ cthickening δ K ⊆ U ∧
      Disjoint (cthickening δ K) (F \ K) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF
  rw [connectedComponentIn_eq_image hp] at hc
  obtain ⟨C,hC,hpC,hCU⟩ := clopen_around_component (⟨p,hp⟩ : F) (hU.preimage continuous_subtype_val)
    (Set.image_subset_iff.mp hc)
  let K := (Subtype.val : F → X) '' C
  have he : (Subtype.val : F → X) ⁻¹' K = C := preimage_image_eq _ Subtype.val_injective
  have hk : IsCompact K := hC.isClosed.isCompact.image continuous_subtype_val
  have hclosed : IsClosed (F \ K) := by
    have eq : (Subtype.val : F → X) '' Cᶜ = F \ K := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a.2, fun ⟨b,hb,eq⟩ => ha (Subtype.val_injective eq ▸ hb)⟩
      · intro h
        exact ⟨⟨_,h.1⟩, fun hx => h.2 ⟨_,hx,rfl⟩,rfl⟩
    rw [← eq]
    exact (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hsub : K ⊆ U \ (F \ K) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hCU hz,fun h => h.2 ⟨_,hz,rfl⟩⟩
  obtain ⟨δ,hd,hdu⟩ := hk.exists_cthickening_subset_open (hU.sdiff hclosed) hsub
  exact ⟨K,δ,hk,hd,⟨_,hpC,rfl⟩,fun x ⟨z,_,eq⟩ => eq ▸ z.property,he ▸ hC,
    fun _ hy => (hdu hy).1, Set.disjoint_left.mpr fun _ hy => (hdu hy).2⟩

end Arms19
