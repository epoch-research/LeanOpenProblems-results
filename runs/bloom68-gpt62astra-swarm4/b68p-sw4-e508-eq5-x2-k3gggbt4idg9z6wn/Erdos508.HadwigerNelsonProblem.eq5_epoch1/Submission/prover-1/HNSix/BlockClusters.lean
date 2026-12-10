import Mathlib

/-! Finite clopen partitions of a compact hue carrier. No local connectedness assumption:
components need not be open and need not constitute a finite partition. -/
namespace HNSix.Blocks
open Set Metric Topology

section Refinement
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A compact Hausdorff component has a clopen neighborhood inside any open set containing it. -/
theorem clopen_of_component_subset {x : X} {U : Set X} (ho : IsOpen U)
    (hc : connectedComponent x ⊆ U) : ∃ P : Set X, IsClopen P ∧ x ∈ P ∧ P ⊆ U := by
  let I := {s : Set X // IsClopen s ∧ x ∈ s}
  have : Nonempty I := ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩
  have hd : Directed (· ≥ ·) (fun s : I => s.val) := by
    intro a b
    exact ⟨⟨a.1 ∩ b.1, a.2.1.inter b.2.1, a.2.2, b.2.2⟩, inter_subset_left, inter_subset_right⟩
  rw [connectedComponent_eq_iInter_isClopen] at hc
  obtain ⟨s, hs⟩ := exists_subset_nhds_of_compactSpace hd (fun i => i.2.1.isClosed)
    (fun y hy => ho.mem_nhds (hc hy))
  exact ⟨s, s.2.1, s.2.2, hs⟩

/-- Finite quotient subordinate to a family of open neighborhoods of components. The witness
`x` indexing a neighborhood need not project to `v` in the resulting partition. -/
theorem exists_quotient_refining (U : X → Set X) (ho : ∀ x, IsOpen (U x))
    (hc : ∀ x, connectedComponent x ⊆ U x) :
    ∃ q : DiscreteQuotient X, ∀ v : q, ∃ x, q.proj ⁻¹' {v} ⊆ U x := by
  classical
  choose P hP hxP hPU using fun x => clopen_of_component_subset (ho x) (hc x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover P (fun x => (hP x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x, hxP x⟩)
  let Q := fun x => DiscreteQuotient.ofIsClopen (hP x)
  let q := s.inf Q
  refine ⟨q, fun v => ?_⟩
  obtain ⟨a, rfl⟩ := q.proj_surjective v
  obtain ⟨x, hx, ha⟩ := mem_iUnion₂.mp (hs (mem_univ a))
  have hle : q ≤ Q x := Finset.inf_le hx
  refine ⟨x, fun y hy => hPU x ?_⟩
  have hrel := hle (Quotient.exact' (show q.proj a = q.proj y from hy.symm))
  exact (show a ∈ P x ↔ y ∈ P x from hrel).mp ha

end Refinement

section Metric
variable {X : Type*} [MetricSpace X]

/-- A finite partition into clopen compact fibers of diameter `< d + η`; on the finite set of
marks the partition distinguishes different *actual* components. -/
theorem exists_marked_quotient [CompactSpace X] (M : Set X) (hM : M.Finite) {d η : ℝ}
    (hd : ∀ x : X, diam (connectedComponent x) ≤ d) (hη : 0 < η) :
    ∃ q : DiscreteQuotient X, (∀ v : q, diam (q.proj ⁻¹' {v}) < d + η) ∧
      ∀ x ∈ M, ∀ y ∈ M, q.proj x = q.proj y → y ∈ connectedComponent x := by
  let r := η / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let U (x : X) := thickening r (connectedComponent x) \ (M \ connectedComponent x)
  have hopen (x : X) : IsOpen (U x) :=
    isOpen_thickening.sdiff (hM.subset sdiff_subset).isClosed
  have hcomp (x : X) : connectedComponent x ⊆ U x :=
    fun y hy => ⟨self_subset_thickening hr _ hy, fun h => h.2 hy⟩
  obtain ⟨q, hq⟩ := exists_quotient_refining U hopen hcomp
  refine ⟨q, fun v => ?_, fun x hx y hy heq => ?_⟩
  · obtain ⟨a, ha⟩ := hq v
    calc diam (q.proj ⁻¹' {v}) ≤ diam (thickening r (connectedComponent a)) :=
          diam_mono (ha.trans sdiff_subset) isBounded_of_compactSpace
      _ ≤ diam (connectedComponent a) + 2*r := diam_thickening_le _ hr.le
      _ < d + η := by dsimp [r]; linarith [hd a]
  · obtain ⟨a, ha⟩ := hq (q.proj x)
    have hx' : x ∈ connectedComponent a := by
      by_contra hn; exact (ha (show q.proj x = q.proj x from rfl)).2 ⟨hx, hn⟩
    rw [← connectedComponent_eq hx']
    by_contra hn; exact (ha heq.symm).2 ⟨hy, hn⟩

/-- An ambient cluster of the compact carrier `F`, indexed by an element of its quotient. -/
def cluster {F : Set X} (q : DiscreteQuotient F) (v : q) : Set X :=
  Subtype.val '' (q.proj ⁻¹' {v})

theorem cluster_subset {F : Set X} (q : DiscreteQuotient F) (v : q) : cluster q v ⊆ F :=
  fun _ ⟨x, _, e⟩ => e ▸ x.property

@[simp] theorem mem_cluster_iff {F : Set X} {q : DiscreteQuotient F} {v : q} (x : F) :
    x.val ∈ cluster q v ↔ q.proj x = v := by simp [cluster]

theorem cluster_preimage_clopen {F : Set X} (q : DiscreteQuotient F) (v : q) :
    IsClopen ((Subtype.val : F → X) ⁻¹' cluster q v) := by
  convert q.isClopen_preimage {v} using 1
  ext x
  exact mem_cluster_iff x

@[simp] theorem iUnion_cluster {F : Set X} (q : DiscreteQuotient F) : ⋃ v, cluster q v = F := by
  apply Subset.antisymm (iUnion_subset (cluster_subset q))
  intro x hx
  let a : F := ⟨x, hx⟩
  exact mem_iUnion.mpr ⟨q.proj a, (mem_cluster_iff a).mpr rfl⟩

theorem cluster_nonempty {F : Set X} (q : DiscreteQuotient F) (v : q) : (cluster q v).Nonempty :=
  let ⟨x, hx⟩ := q.proj_surjective v
  ⟨x.val, (mem_cluster_iff x).mpr hx⟩

theorem cluster_pairwise {F : Set X} (q : DiscreteQuotient F) :
    Pairwise (fun v w : q => Disjoint (cluster q v) (cluster q w)) := by
  intro v w hvw
  apply disjoint_left.mpr
  rintro x hx hw
  let a : F := ⟨x, cluster_subset q v hx⟩
  exact hvw (((mem_cluster_iff a).mp hx).symm.trans ((mem_cluster_iff a).mp hw))

theorem cluster_compact {F : Set X} (hF : IsCompact F) (q : DiscreteQuotient F) (v : q) :
    IsCompact (cluster q v) := by
  let := isCompact_iff_compactSpace.mp hF
  exact (q.isClosed_preimage {v}).isCompact.image continuous_subtype_val

/-- A jointly indexed hue family. `F i` is the compact restriction to the domain. The finite
ambient set `M` may include marks lying outside an individual carrier. -/
theorem exists_hue_quotients {H : Type*} (F : H → Set X) (hF : ∀ i, IsCompact (F i))
    (M : Set X) (hM : M.Finite) {d η : ℝ} (hη : 0 < η)
    (hd : ∀ i, ∀ x ∈ F i, diam (connectedComponentIn (F i) x) ≤ d) :
    ∃ q : (i : H) → DiscreteQuotient (F i), (∀ i, Finite (q i)) ∧
      (∀ i (v : q i), diam (cluster (q i) v) < d + η) ∧
      ∀ i (v : q i), ∀ x ∈ M, ∀ y ∈ M, x ∈ cluster (q i) v → y ∈ cluster (q i) v →
        y ∈ connectedComponentIn (F i) x := by
  classical
  let (i : H) : CompactSpace (F i) := isCompact_iff_compactSpace.mp (hF i)
  have hd' (i : H) (x : F i) : diam (connectedComponent x) ≤ d := by
    have := hd i x x.property
    rwa [connectedComponentIn_eq_image x.property, isometry_subtype_coe.diam_image] at this
  choose q hqd hqc using fun i => exists_marked_quotient (Subtype.val ⁻¹' M)
    (hM.preimage Subtype.val_injective.injOn) (hd' i) hη
  refine ⟨q, fun i => inferInstance, fun i v => ?_, fun i v x hx y hy hxv hyv => ?_⟩
  · dsimp only [cluster]
    rw [isometry_subtype_coe.diam_image]
    exact hqd i v
  · let a : F i := ⟨x, cluster_subset _ _ hxv⟩
    let b : F i := ⟨y, cluster_subset _ _ hyv⟩
    rw [connectedComponentIn_eq_image a.property]
    exact ⟨b, hqc i a hx b hy (((mem_cluster_iff a).mp hxv).trans ((mem_cluster_iff b).mp hyv).symm), rfl⟩

end Metric
end HNSix.Blocks
