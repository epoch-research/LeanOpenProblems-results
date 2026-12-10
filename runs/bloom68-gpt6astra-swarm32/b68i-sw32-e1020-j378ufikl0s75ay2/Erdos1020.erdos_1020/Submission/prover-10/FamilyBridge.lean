import Submission.Shifting
import Submission.ShiftedLink

/-! Bridges between finite-set families and hypergraphs, and the shifted deletion/link split. -/

namespace Erdos1020

section SetBridge
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Regard a finset family as a set of sets. -/
def setFamily (F : Finset (Finset α)) : Set (Set α) :=
  (fun e : Finset α => (e : Set α)) '' (F : Set (Finset α))

lemma setFamily_ncard (F : Finset (Finset α)) : (setFamily F).ncard = F.card := by
  rw [setFamily, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

lemma hasMatching_iff_setFamily (F : Finset (Finset α)) (k : ℕ) :
    HasMatching F k ↔
      ∃ M ⊆ setFamily F, M.ncard = k ∧ M.PairwiseDisjoint id := by
  classical
  constructor
  · rintro ⟨M, hMF, hMk, hM⟩
    refine ⟨setFamily M, Set.image_mono hMF, ?_, ?_⟩
    · rw [setFamily_ncard, hMk]
    · rintro a ⟨s, hs, rfl⟩ b ⟨t, ht, rfl⟩ hst
      exact Finset.disjoint_coe.mpr (hM hs ht (fun h => hst (congrArg _ h)))
  · rintro ⟨M, hMF, hMk, hM⟩
    let P : Set (Finset α) := (fun e : Finset α => (e : Set α)) ⁻¹' M
    let N := (Set.toFinite P).toFinset
    have hN (e : Finset α) : e ∈ N ↔ (e : Set α) ∈ M := by simp [N, P]
    refine ⟨N, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨d, hd, hde⟩ := hMF ((hN e).mp he)
      exact Finset.coe_injective hde ▸ hd
    · have hcoe : (N : Set (Finset α)) = P := by ext e; exact hN e
      rw [← Set.ncard_coe_finset, hcoe]
      exact (Set.ncard_preimage_of_injective_subset_range Finset.coe_injective
        (hMF.trans (Set.image_subset_range _ _))).trans hMk
    · intro e he d hd hed
      exact Finset.disjoint_coe.mp
        (hM ((hN e).mp he) ((hN d).mp hd) (fun h => hed (Finset.coe_injective h)))

/-- All finite edges of a set family; finiteness of the vertex type makes this exact. -/
noncomputable def toFamily (E : Set (Set α)) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter fun e => (e : Set α) ∈ E

@[simp] lemma mem_toFamily (E : Set (Set α)) (e : Finset α) :
    e ∈ toFamily E ↔ (e : Set α) ∈ E := by
  classical
  simp [toFamily]

lemma setFamily_toFamily (E : Set (Set α)) : setFamily (toFamily E) = E := by
  classical
  ext e
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (mem_toFamily E d).mp hd
  · intro he
    refine ⟨(Set.toFinite e).toFinset, ?_, by simp⟩
    simpa using he

lemma card_toFamily (E : Set (Set α)) : (toFamily E).card = E.ncard := by
  rw [← setFamily_ncard, setFamily_toFamily]

/-- A family as a hypergraph with the entire ambient vertex set. -/
def familyHypergraph (F : Finset (Finset α)) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := setFamily F
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

end SetBridge

/-- The UV definition of shiftedness implies the edge replacement formulation. -/
lemma IsShifted.leftCompressed {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsShifted F) : Erdos1020Support.LeftCompressed F := by
  intro e he i j hij hje hie
  have h := UV.compress_mem_compression (u := ({i} : Finset (Fin n)))
    (v := ({j} : Finset (Fin n))) he
  rw [(hF i j hij).eq, UV.compress_of_disjoint_of_le
    (by simpa using hie) (by simpa using hje)] at h
  have heq : (e ⊔ {i}) \ {j} = insert i (e.erase j) := by
    have hne : i ≠ j := ne_of_lt hij
    ext x
    simp only [Finset.sup_eq_union, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
    aesop
  rwa [heq] at h

/-- Restrict along the embedding, never using a total inverse on `Fin (n+1)`. -/
noncomputable def restrictFamily {n : ℕ} (F : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin n)) :=
  F.preimage (Finset.map Fin.castSuccEmb) (Finset.map_injective _).injOn

@[simp] lemma mem_restrictFamily {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    {e : Finset (Fin n)} : e ∈ restrictFamily F ↔ e.map Fin.castSuccEmb ∈ F :=
  Finset.mem_preimage

lemma map_preimage_castSucc {n : ℕ} (e : Finset (Fin (n + 1)))
    (he : Fin.last n ∉ e) :
    (e.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn).map Fin.castSuccEmb = e := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp hy
  · intro hx
    have hxl : x ≠ Fin.last n := by rintro rfl; exact he hx
    obtain ⟨y, rfl⟩ := Fin.eq_castSucc_of_ne_last hxl
    exact Finset.mem_map.mpr ⟨y, Finset.mem_preimage.mpr hx, rfl⟩

lemma card_restrictFamily {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (hF : ∀ e ∈ F, Fin.last n ∉ e) : (restrictFamily F).card = F.card := by
  classical
  rw [restrictFamily, Finset.card_preimage]
  congr 1
  apply Finset.filter_true_of_mem
  intro e he
  exact ⟨e.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn,
    map_preimage_castSucc e (hF e he)⟩

lemma sized_restrictFamily {n r : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : (F : Set (Finset (Fin (n + 1)))).Sized r) :
    (restrictFamily F : Set (Finset (Fin n))).Sized r := by
  intro e he
  simpa using hF (mem_restrictFamily.mp he)

lemma not_hasMatching_restrictFamily {n k : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : ¬ HasMatching F k) : ¬ HasMatching (restrictFamily F) k := by
  classical
  rintro ⟨M, hMF, hMk, hM⟩
  apply hF
  refine ⟨M.image (Finset.map Fin.castSuccEmb), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact mem_restrictFamily.mp (hMF hd)
  · rw [Finset.card_image_of_injective _ (Finset.map_injective _), hMk]
  · intro e he d hd hed
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.disjoint_map _).mpr (hM he' hd' (fun h => hed (congrArg _ h)))

/-- Shift first, then split into deletion and last link, both on the smaller vertex set.
The link is matching-free because `r * k ≤ n + 1`. -/
theorem exists_matching_free_split {n r k : ℕ}
    (F : Finset (Finset (Fin (n + 1)))) (hr : 0 < r) (hrk : r * k ≤ n + 1)
    (hsize : (F : Set (Finset (Fin (n + 1)))).Sized r)
    (hfree : ¬ HasMatching F k) :
    ∃ D L : Finset (Finset (Fin n)),
      D.card + L.card = F.card ∧
      (D : Set (Finset (Fin n))).Sized r ∧
      (L : Set (Finset (Fin n))).Sized (r - 1) ∧
      ¬ HasMatching D k ∧ ¬ HasMatching L k := by
  classical
  obtain ⟨G, hGcard, hGsize, hGfree, hGshift⟩ :=
    exists_shifted_matching_free F hsize hfree
  let v := Fin.last n
  let D := G.filter fun e => v ∉ e
  let L := Erdos1020Support.vertexLink G v
  have hDavoid : ∀ e ∈ D, Fin.last n ∉ e := fun _ he => (Finset.mem_filter.mp he).2
  have hLavoid : ∀ e ∈ L, Fin.last n ∉ e := fun _ he =>
    (Erdos1020Support.mem_vertexLink.mp he).1
  have hDsize : (D : Set (Finset (Fin (n + 1)))).Sized r :=
    fun _ he => hGsize (Finset.mem_filter.mp he).1
  have hLsize : (L : Set (Finset (Fin (n + 1)))).Sized (r - 1) := by
    intro e he
    obtain ⟨hve, heG⟩ := Erdos1020Support.mem_vertexLink.mp he
    have h := hGsize heG
    rw [Finset.card_insert_of_notMem hve] at h
    omega
  have hDfree : ¬ HasMatching D k := by
    rintro ⟨M, hMD, hMk, hM⟩
    exact hGfree ⟨M, fun _ he => (Finset.mem_filter.mp (hMD he)).1, hMk, hM⟩
  have hLfree : ¬ HasMatching L k :=
    Erdos1020Support.matchingFree_last_vertexLink G hr hrk
      (fun _ he => hGsize he) hGfree hGshift.leftCompressed
  have hLcard : L.card = (G.filter fun e => v ∈ e).card := by
    apply Finset.card_image_iff.mpr
    intro e he d hd hed
    have he' := (Finset.mem_filter.mp he).2
    have hd' := (Finset.mem_filter.mp hd).2
    simpa only [Finset.insert_erase he', Finset.insert_erase hd'] using
      congrArg (fun s : Finset (Fin (n + 1)) => insert v s) hed
  refine ⟨restrictFamily D, restrictFamily L, ?_, sized_restrictFamily hDsize,
    sized_restrictFamily hLsize, not_hasMatching_restrictFamily hDfree,
    not_hasMatching_restrictFamily hLfree⟩
  rw [card_restrictFamily D hDavoid, card_restrictFamily L hLavoid, hLcard]
  have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun e => v ∈ e)
  change (G.filter fun e => v ∉ e).card + (G.filter fun e => v ∈ e).card = F.card
  omega

end Erdos1020
