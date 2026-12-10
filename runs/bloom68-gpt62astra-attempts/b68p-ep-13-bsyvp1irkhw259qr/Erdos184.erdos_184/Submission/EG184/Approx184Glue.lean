import Submission.EG184.Approx184Routing

/-! # Combining the approximate packings of the pieces of a cut split -/
open SimpleGraph
open scoped Classical

namespace EG184Work.CFS
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Combine local remainders after identifying each local vertex type with its
own image in the ambient type. Only disjointness of *edges* of the blocks is
needed. The cost bound is obtained by gluing decompositions of their covered
graphs; it does not use monotonicity of `cost`. -/
theorem glue_local_images {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    (f : ∀ i, T i ↪ V) (J R : ∀ i, SimpleGraph (T i))
    (hle : ∀ i, (J i).map (f i) ≤ G)
    (hsep : Pairwise fun i j ↦ Disjoint ((J i).map (f i)).edgeSet ((J j).map (f j)).edgeSet) :
    ∃ Z ≤ G, Z.edgeFinset.card ≤ (G \ ⨆ i, (J i).map (f i)).edgeFinset.card +
      ∑ i, (R i).edgeFinset.card ∧ cost (G \ Z) ≤ ∑ i, cost (J i \ R i) := by
  classical
  let block (i) := (J i).map (f i)
  let keep (i) := (J i \ R i).map (f i)
  let K := ⨆ i, keep i
  have hsub (i) : keep i ≤ block i := map_monotone _ sdiff_le
  have hKG : K ≤ G := iSup_le fun i ↦ (hsub i).trans (hle i)
  refine ⟨G \ K, sdiff_le, ?_, ?_⟩
  · let boundary := G \ ⨆ i, block i
    let leftovers (i) := ((R i).map (f i)).edgeFinset
    have subset : (G \ K).edgeFinset ⊆ boundary.edgeFinset ∪ Finset.univ.biUnion leftovers := by
      intro e he
      have h := mem_edgeFinset.mp he
      rw [edgeSet_sdiff] at h
      by_cases hb : e ∈ (⨆ i, block i).edgeSet
      · rw [edgeSet_iSup] at hb
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
        rw [show (block i).edgeSet = (f i).sym2Map '' (J i).edgeSet from edgeSet_map ..] at hi
        obtain ⟨e', he', rfl⟩ := hi
        have hr : e' ∈ (R i).edgeSet := by
          by_contra hn
          apply h.2
          rw [show K.edgeSet = ⋃ i, (keep i).edgeSet from edgeSet_iSup]
          apply Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [show (keep i).edgeSet = (f i).sym2Map '' (J i \ R i).edgeSet from edgeSet_map ..,
            edgeSet_sdiff]
          exact ⟨e', ⟨he',hn⟩, rfl⟩
        apply Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩)
        apply mem_edgeFinset.mpr; rw [edgeSet_map]; exact ⟨e', hr, rfl⟩
      · apply Finset.mem_union_left _ (mem_edgeFinset.mpr ?_)
        change e ∈ (G \ ⨆ i, block i).edgeSet
        rw [edgeSet_sdiff]; exact ⟨h.1,hb⟩
    have hMaps (i) : (leftovers i).card = (R i).edgeFinset.card := by
      simpa only [leftovers, edgeFinset_card, Set.fintypeCard_eq_ncard] using card_edgeFinset_map (f i) (R i)
    have hnum := (Finset.card_le_card subset).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans_eq
        (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hMaps i)) boundary.edgeFinset.card))
    simpa only [boundary, block, edgeFinset_card, Set.fintypeCard_eq_ncard] using hnum
  · rw [sdiff_sdiff_eq_self hKG]
    let P (i : ι) : K.Subgraph := SimpleGraph.toSubgraph (keep i) (le_iSup keep i)
    have hp (i) : (P i).edgeSet = (keep i).edgeSet := rfl
    have hc (i) : cost (P i).coe = cost (J i \ R i) := by
      rw [← cost_spanningCoe]
      exact cost_map ..
    have hd (i j) (hij : i ≠ j) : Disjoint (P i).edgeSet (P j).edgeSet := by
      rw [hp, hp]; exact (hsep hij).mono (edgeSet_mono (hsub i)) (edgeSet_mono (hsub j))
    have hu : (⋃ i, (P i).edgeSet) = K.edgeSet := edgeSet_iSup.symm
    simpa only [hc] using cost_le_sum_cost_of_partition P hd hu

/-- Ambient graph consisting of the disjoint induced blocks of a vertex split. -/
noncomputable def blockUnion {ι : Type*} (G : SimpleGraph V) (S : ι → Finset V) :=
  ⨆ i, (G.induce (S i : Set V)).map (Function.Embedding.subtype (· ∈ S i))

/-- Vertex-block version, with the boundary charged *once*, separately from
all local remainders. `ι` may be empty. -/
theorem glue_local_blocks {ι : Type*} [Fintype ι] (S : ι → Finset V)
    (hd : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (R : ∀ i, SimpleGraph (S i : Set V)) :
    ∃ Z ≤ G, Z.edgeFinset.card ≤ (G \ blockUnion G S).edgeFinset.card + ∑ i, (R i).edgeFinset.card ∧
      cost (G \ Z) ≤ ∑ i, cost (G.induce (S i : Set V) \ R i) := by
  let f (i) := Function.Embedding.subtype (· ∈ S i)
  apply glue_local_images f (fun i ↦ G.induce (S i : Set V)) R (fun _ ↦ map_comap_le ..)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  induction e using Sym2.ind with | h x y =>
    obtain ⟨a, b, _, rfl, rfl⟩ := (map_adj ..).mp hi
    obtain ⟨c, d, _, hc, _⟩ := (map_adj ..).mp hj
    have eq : c.val = a.val := hc
    exact (Finset.disjoint_left.mp (hd hij)) a.prop (eq ▸ c.prop)

/-- The local nonlinear bounds sum with no factor depending on the number
of blocks. This form also works for empty blocks or empty ambient graphs. -/
theorem sum_rpow_masses {ι : Type*} [Fintype ι] (m : ι → ℕ) {n : ℕ} {α : ℝ}
    (hm : ∑ i, m i ≤ n) (hα : 0 ≤ α) :
    ∑ i, ((m i : ℝ) ^ α * m i) ≤ (n : ℝ) ^ α * n := by
  have hmi (i) : m i ≤ n := (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans hm
  calc
    ∑ i, ((m i : ℝ) ^ α * m i) ≤ ∑ i, ((n : ℝ) ^ α * m i) := by
      gcongr with i; exact_mod_cast hmi i
    _ = (n : ℝ) ^ α * ∑ i, (m i : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)

end EG184Work.CFS
