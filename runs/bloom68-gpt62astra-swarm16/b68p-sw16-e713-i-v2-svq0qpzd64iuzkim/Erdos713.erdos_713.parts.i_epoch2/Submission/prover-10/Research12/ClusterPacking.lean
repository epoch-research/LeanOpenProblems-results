import FormalConjecturesUtil

/-! Finite packing of disjoint clusters from near-uniform twin balls. -/
namespace Erdos713.Cluster
open Finset

variable {V : Type*} [DecidableEq V]

/-- Given inner and outer balls around the candidate centers `s`, suppose two
intersecting inner balls have their centers lying in one another's outer ball.
One can select centers and disjoint clusters, each lying between the selected
center's inner and outer ball, that cover all the candidate centers. The inner
balls may contain noncenters. -/
theorem pack (s : Finset V) (I O : V → Finset V)
    (hi : ∀ i ∈ s, I i ⊆ O i) (ho : ∀ i ∈ s, i ∈ O i)
    (cover : ∀ i ∈ s, ∀ j ∈ s, ¬ Disjoint (I i) (I j) → j ∈ O i) :
    ∃ c : Finset V, c ⊆ s ∧ ∃ p : V → Finset V,
      (∀ i ∈ c, I i ⊆ p i ∧ p i ⊆ O i) ∧
      ((↑c : Set V).PairwiseDisjoint p) ∧ s ⊆ c.biUnion p := by
  classical
  let t : Finset (Finset V) := s.powerset.filter (fun u : Finset V ↦ (↑u : Set V).PairwiseDisjoint I)
  have ht : t.Nonempty := ⟨∅, by simp [t]⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image t card ht
  obtain ⟨hcs', hpair⟩ := mem_filter.mp hc
  have hcs := mem_powerset.mp hcs'
  have hcover (j : V) (hj : j ∈ s) : ∃ i ∈ c, j ∈ O i := by
    by_cases hjc : j ∈ c
    · exact ⟨j,hjc,ho j hj⟩
    by_contra! hn
    have hd (i) (hic : i ∈ c) : Disjoint (I i) (I j) := by
      by_contra h
      exact hn i hic (cover i (hcs hic) j hj h)
    have hc' : insert j c ∈ t := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hj hcs), ?_⟩
      intro a ha b hb hne
      simp only [mem_coe,mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · exact False.elim (hne rfl)
      · exact (hd _ hb).symm
      · exact hd _ ha
      · exact hpair ha hb hne
    have hbad := hmax _ hc'
    simp [card_insert_of_notMem hjc] at hbad
  let U := c.biUnion I ∪ s
  have hassign : ∀ v ∈ U, ∃ i ∈ c, v ∈ O i ∧ ∀ j ∈ c, v ∈ I j → j = i := by
    intro v hv
    by_cases hvI : v ∈ c.biUnion I
    · obtain ⟨i, hic, hvi⟩ := mem_biUnion.mp hvI
      refine ⟨i, hic, hi i (hcs hic) hvi, ?_⟩
      intro j hj hvj
      by_contra hne
      exact disjoint_left.mp (hpair hj hic hne) hvj hvi
    · obtain ⟨i,hic,hvi⟩ := hcover v ((mem_union.mp hv).resolve_left hvI)
      exact ⟨i,hic,hvi,fun j hj h ↦ (hvI (mem_biUnion.mpr ⟨j,hj,h⟩)).elim⟩
  choose! f hfc hfo hfI using hassign
  let p (i : V) := U.filter (fun v ↦ f v = i)
  refine ⟨c, hcs, p, ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · intro v hv
      have hvU : v ∈ U := mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hv⟩)
      exact mem_filter.mpr ⟨hvU,(hfI v hvU i hi hv).symm⟩
    · intro v hv
      obtain ⟨hv', h⟩ := mem_filter.mp hv
      exact h ▸ hfo v hv'
  · intro i _ j _ hne
    exact disjoint_left.mpr (fun _ hv hv' ↦ hne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hv').2))
  · intro v hv
    have h : v ∈ U := mem_union_right _ hv
    exact mem_biUnion.mpr ⟨f v, hfc v h, mem_filter.mpr ⟨h,rfl⟩⟩

end Erdos713.Cluster
