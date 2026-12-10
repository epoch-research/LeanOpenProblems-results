import Submission.EG.AssemblyDefs
import Submission.EG.FringeCompress

/-! # Fringe jobs for a staged graph

Each primary color spends part of its boundary on long-path and wedge
batches. Unite the three disjoint edge splits, and retain the frozen edges,
representatives, and literal exterior for compression.
-/
namespace EG
open Filter Fringe

/-- Extract the boundary batches of a staged graph, with a compressible
remainder even after adjoining all the literal exterior edges. -/
theorem fringe_jobs : ∀ᶠ N : ℕ in atTop, ∀ {n0 : ℕ} {S : Finset ℕ} {E : Edges ℕ}
    {U H Z : Finset ℕ} {col : ℕ → Fin 3} {R I G O : Edges ℕ}, S.card = N →
    Staged N n0 S E U H Z col R I G O →
    ∃ (B : Finset Batch) (Q : Finset ℕ) (M : Edges ℕ), FringeJobs N S U G O col B Q M := by
  classical
  filter_upwards [eventually_slices, eventually_pin_slack] with N phases slack
  intro n0 S E U H Z col R I G O hcard st
  have hd : Disjoint U Z := Finset.disjoint_sdiff.mono_right st.Zsub
  have hUS : U ∪ Z ⊆ S := Finset.union_subset st.Usub (st.Zsub.trans Finset.sdiff_subset)
  choose B Q M h using phases U Z G col hd ((Finset.card_le_card hUS).trans_eq hcard) st.boundary st.bounded
  let allB := Finset.univ.biUnion B
  let allQ := Finset.univ.biUnion Q
  let allM := Finset.univ.biUnion M
  have sub (i) := Finset.union_subset_iff.mp (h i).cover.subset
  have support (i) {b : Batch} (hb : b ∈ B i) : b.edges ⊆ part G U Z col i :=
    (Finset.subset_biUnion_of_mem Batch.edges hb).trans (sub i).1
  have apart {i j : Fin 3} (hne : i ≠ j) := parts_disjoint (col := col) hd st.boundary hne
  have edges : batchEdges allB = Finset.univ.biUnion (fun i => batchEdges (B i)) :=
    Finset.biUnion_biUnion Finset.univ B Batch.edges
  have six {n : ℕ} {a : Fin 3 → ℕ} {k : ℝ} (hs : n ≤ ∑ i, a i) (ha : ∀ i, (a i : ℝ) ≤ 2 * k) :
      (n : ℝ) ≤ 6 * k := (three_bound hs ha).trans_eq (by ring)
  refine ⟨allB, allQ, allM, {
    good := ?_
    union_eq := ?_
    dj := ?_
    comp := compress_remainder st.Usub st.Zsub hd st.boundary st.outside h
    pinBound := ?_
    cost := ?_
    count := ?_
    width := ?_
    load := ?_ }⟩
  · constructor
    · intro b hb
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
      exact (h i).good.valid b hi
    · intro b hb c hc hne
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
      by_cases hij : i = j
      · subst j; exact (h i).good.dj hi hj hne
      · exact (apart hij).mono (support i hi) (support j hj)
  · calc
      batchEdges allB ∪ allM = Finset.univ.biUnion (fun i => batchEdges (B i) ∪ M i) := by
        rw [edges, Finset.biUnion_union]
      _ = Finset.univ.biUnion (part G U Z col) := Finset.biUnion_congr rfl fun i _ => (h i).cover
      _ = G := parts_cover st.boundary
  · rw [edges]
    apply (Finset.disjoint_biUnion_left ..).mpr
    intro i _
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro j _
    by_cases hij : i = j
    · subst j; exact (h i).dj
    · exact (apart hij).mono (sub i).1 (sub j).2
  · exact (three_bound (Finset.card_biUnion_le (t := Q)) fun i => (h i).npin).trans slack
  · exact six (Finset.card_biUnion_le (t := B)) fun i => (h i).cost
  · exact six (sum_biUnion_le Finset.univ B fun b => b.paths.length) fun i => (h i).count
  · intro b hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
    exact (h i).width b hi
  · intro x
    exact six (sum_biUnion_le Finset.univ B fun b => b.load x) fun i => (h i).load x

end EG
