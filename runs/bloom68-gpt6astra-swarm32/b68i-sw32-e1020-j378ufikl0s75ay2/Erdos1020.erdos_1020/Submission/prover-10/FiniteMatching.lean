import FormalConjecturesUtil

/-! Elementary cardinality and embedding facts for finite uniform hypergraphs. -/

namespace Erdos1020Aux

lemma uniform_edges_card_le {n r : ℕ} (H : Hypergraph (Fin n))
    (h : ∀ e ∈ H.edgeSet, e.ncard = r) :
    H.edgeSet.ncard ≤ n.choose r := by
  have hs : H.edgeSet ⊆ {e : Set (Fin n) | e ⊆ Set.univ ∧ e.ncard = r} := by
    intro e he
    exact ⟨Set.subset_univ _, h e he⟩
  have hc := Set.ncard_powerset_ncard (Set.toFinite (Set.univ : Set (Fin n))) r
  simpa using (Set.ncard_le_ncard hs).trans_eq hc

lemma pairwiseDisjoint_uniform_mul_le {n r : ℕ} {M : Set (Set (Fin n))}
    (hM : M.PairwiseDisjoint id) (hr : ∀ e ∈ M, e.ncard = r) :
    r * M.ncard ≤ n := by
  classical
  have hcard := (Set.toFinite M).ncard_biUnion (fun e _ => Set.toFinite e) hM
  have hsum : (∑ᶠ e ∈ M, e.ncard) = M.ncard * r := by
    rw [finsum_mem_congr rfl hr,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M)]
    simp [Set.ncard_eq_toFinset_card M (Set.toFinite M)]
  have hu : (⋃ e ∈ M, e).ncard ≤ n := by
    simpa using (Set.ncard_le_card (⋃ e ∈ M, e))
  rw [hcard, hsum, Nat.mul_comm] at hu
  exact hu

lemma no_matching_of_lt_mul {n r k : ℕ} (h : n < r * k)
    {E : Set (Set (Fin n))} (hr : ∀ e ∈ E, e.ncard = r) :
    ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hME, hMk, hM⟩
  have hc := pairwiseDisjoint_uniform_mul_le hM (fun e he => hr e (hME he))
  rw [hMk] at hc
  omega

noncomputable def completeUniform (n r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

lemma completeUniform_ncard (n r : ℕ) : (completeUniform n r).edgeSet.ncard = n.choose r := by
  have hc := Set.ncard_powerset_ncard (Set.toFinite (Set.univ : Set (Fin n))) r
  simpa [completeUniform] using hc


lemma no_matching_image {α β : Type*} {k : ℕ} {E : Set (Set α)}
    (g : α → β) (hg : Function.Injective g)
    (hE : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ¬ ∃ M ⊆ (Set.image g) '' E, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hME, hMk, hM⟩
  have hgi : Function.Injective (Set.image g) := Set.image_injective.mpr hg
  have hsub : (Set.image g) ⁻¹' M ⊆ E := by
    intro e he
    obtain ⟨d, hd, hed⟩ := hME he
    exact hgi hed ▸ hd
  have hcard : ((Set.image g) ⁻¹' M).ncard = k := by
    rw [Set.ncard_preimage_of_injective_subset_range hgi
      (hME.trans (Set.image_subset_range _ _)), hMk]
  apply hE
  refine ⟨(Set.image g) ⁻¹' M, hsub, hcard, ?_⟩
  intro e he d hd hed
  exact (Set.disjoint_image_iff hg).mp (hM he hd (fun h => hed (hgi h)))

noncomputable def paddedImage {α β : Type*} (H : Hypergraph α) (g : α → β) :
    Hypergraph β where
  vertexSet := Set.univ
  edgeSet := (Set.image g) '' H.edgeSet
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

lemma paddedImage_ncard {α β : Type*} (H : Hypergraph α) {g : α → β}
    (hg : Function.Injective g) :
    (paddedImage H g).edgeSet.ncard = H.edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Set.image_injective.mpr hg)

lemma no_matching_mono {α : Type*} {k l : ℕ} {E : Set (Set α)}
    (hkl : k ≤ l) (hE : ¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ¬ ∃ M ⊆ E, M.ncard = l ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hME, hMl, hM⟩
  obtain ⟨N, hNM, hNk⟩ := Set.exists_subset_card_eq (hMl ▸ hkl)
  exact hE ⟨N, hNM.trans hME, hNk, Set.Pairwise.mono hNM hM⟩

end Erdos1020Aux
