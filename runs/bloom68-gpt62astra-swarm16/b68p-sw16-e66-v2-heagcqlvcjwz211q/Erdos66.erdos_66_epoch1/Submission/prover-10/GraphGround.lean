import Submission.StreamGround
import Submission.StreamEdges

/-! # Vertices, row supports and bounds on the canonical key graph -/

namespace Erdos66.Stream.Ground
open Finset
open scoped Classical
noncomputable section

variable {C : Configuration} {j : ℕ → ℕ} {R : ℕ × ℕ → Prop} {n N cut : ℕ} {e : Finset Key}

/-- Expose a raw representative and its physical stage pair for every edge. -/
theorem graph_witness (he : e ∈ C.graphKeys j R n) :
    ∃ z : ℕ × ℕ, z ∈ C.directedSmall j R n ∧ z ∈ C.rawPairs (j z.1) (j z.2) n ∧
      R (j z.1,j z.2) ∧ e = {C.key (j z.1) z.1, C.key (j z.2) z.2} := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  have hm := (mem_filter.mp hz).1
  exact ⟨z,hz,C.raw_of_rows j R n hm,((C.mem_rows ..).mp hm).2.2.2,rfl⟩

theorem graph_supported (hcut : ∀ i k, R (i,k) → (C.rawPairs i k n).Nonempty → cut ≤ i ∧ cut ≤ k)
    (hn : n ≤ N) (he : e ∈ C.graphKeys j R n) : e ⊆ ground C cut N := by
  obtain ⟨z,_,hz,hr,rfl⟩ := graph_witness he
  obtain ⟨hi,hk⟩ := hcut _ _ hr ⟨z,hz⟩
  obtain ⟨hu,hv⟩ := pair_support hz hi hk hn
  exact insert_subset hu (singleton_subset_iff.mpr hv)

theorem graph_supported_all (hn : n ≤ N) (he : e ∈ C.graphKeys j R n) : e ⊆ ground C 0 N :=
  graph_supported (fun _ _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) hn he

/-- The trim/union bound uses the cardinal of the graph's own root set, not that
of the larger ground on which the selector is sampled. -/
theorem graph_roots_le : ((C.graphKeys j R n).biUnion id).card ≤ n+1 := by
  apply (card_le_card _).trans (card_le (C:=C) (cut:=0) (N:=n))
  exact biUnion_subset.mpr fun _ he => graph_supported_all le_rfl he

/-- Definitionally the raw row's unordered supports; no order instance enters here. -/
def rowSupports (C : Configuration) (i k n : ℕ) : Finset (Finset Key) :=
  (C.rawPairs i k n).image (fun z => {C.key i z.1, C.key k z.2})

theorem rowSupports_swap {i k : ℕ} : rowSupports C i k n = rowSupports C k i n := by
  suffices hh : ∀ s t : ℕ, rowSupports C s t n ⊆ rowSupports C t s n from subset_antisymm (hh _ _) (hh _ _)
  intro s t e he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  obtain ⟨hs,ha,hb⟩ := Configuration.mem_rawPairs.mp hz
  refine mem_image.mpr ⟨z.swap, Configuration.mem_rawPairs.mpr ⟨(Nat.add_comm ..).trans hs,hb,ha⟩, ?_⟩
  exact Finset.pair_comm ..

/-- Enough to check either orientation for each live near pair, e.g. membership
in the fixed upper-triangular half-row list or in its transpose. -/
theorem graph_in_rows {T : Finset (ℕ × ℕ)}
    (hcover : ∀ i k, R (i,k) → (C.rawPairs i k n).Nonempty → (i,k) ∈ T ∨ (k,i) ∈ T) :
    C.graphKeys j R n ⊆ T.biUnion (fun u => rowSupports C u.1 u.2 n) := by
  intro e he
  obtain ⟨z,_,hz,hr,rfl⟩ := graph_witness he
  have hmem : {C.key (j z.1) z.1, C.key (j z.2) z.2} ∈ rowSupports C (j z.1) (j z.2) n :=
    mem_image_of_mem _ hz
  rcases hcover _ _ hr ⟨z,hz⟩ with h | h
  · exact mem_biUnion.mpr ⟨_,h,hmem⟩
  · rw [rowSupports_swap] at hmem
    exact mem_biUnion.mpr ⟨_,h,hmem⟩

theorem graph_in_symmetrization (T : Finset (ℕ×ℕ)) :
    C.graphKeys j (fun u => u ∈ T ∨ u.swap ∈ T) n ⊆ T.biUnion (fun u => rowSupports C u.1 u.2 n) :=
  graph_in_rows fun _ _ h _ => h

theorem graph_supported_symm {T : Finset (ℕ×ℕ)}
    (hs : ∀ u ∈ T, cut ≤ u.1 ∧ cut ≤ u.2) (hn : n ≤ N)
    (he : e ∈ C.graphKeys j (fun u => u ∈ T ∨ u.swap ∈ T) n) : e ⊆ ground C cut N := by
  refine graph_supported ?_ hn he
  rintro i k (h|h) _
  · exact hs _ h
  · exact (hs _ h).symm

/-- Transport any two-endpoint fiber bound on live ordered rows to the edge
multiplicity; a row upper bound may depend on both endpoint stages. -/
theorem graph_mult_bound {W : ℕ} (hj : C.ValidIndex j)
    (hf : ∀ i k, R (i,k) → (C.rawPairs i k n).Nonempty → ∀ K : Key×Key,
      ((C.rawPairs i k n).filter (fun z => C.pairKey i k z = K)).card ≤ W)
    (he : e ∈ C.graphKeys j R n) : C.keyMult j R n e ≤ W := by
  obtain ⟨z,hz,ha,hr,rfl⟩ := graph_witness he
  change C.keyMult j R n (C.repSupport j z) ≤ W
  rw [C.mult_eq_fiber j R n hj hz]
  exact hf _ _ hr ⟨z,ha⟩ _

end
end Erdos66.Stream.Ground
