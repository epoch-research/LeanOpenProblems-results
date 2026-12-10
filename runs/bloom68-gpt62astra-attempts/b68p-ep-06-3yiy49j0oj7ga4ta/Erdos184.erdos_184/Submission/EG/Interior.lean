import Submission.EG.InteriorBatches

/-! # Internal phase of the dense reduction

Reserve four spokes per hub and colour. Partition the nonreserved edges by
an omitted colour and apply the path partition separately in each part. Each
extended path is its own batch. The only edges left over are unused spokes,
which are retained literally, one edge per singleton piece.
-/
namespace EG
open Filter Interior

/-- Section 4: cover all internal and high-hub edges by one-path batches and
at most twelve literal single edges per working vertex. -/
theorem internal_phase : ∀ᶠ N : ℕ in atTop, ∀ (U H : Finset ℕ) (E : Edges ℕ) (col : ℕ → Fin 3),
    Disjoint U H → H.card ≤ U.card → U.card ≤ N → On E (U ∪ H) → NoCross E H H →
    (∀ z ∈ H, pw N 400 ≤ ((adjIn E z U).card : ℝ)) →
    (∀ z ∈ H, ColorBalanced col (adjIn E z U)) →
    ∃ (B : Finset Batch) (K : Edges ℕ), Batches B U col ∧ batchEdges B ∪ K = E ∧
      Disjoint (batchEdges B) K ∧ K.card ≤ 12 * U.card ∧ B.card ≤ 6 * U.card ∧
      batchCalls B ≤ 6 * U.card ∧ (∀ b ∈ B, b.paths.length = 1) ∧
      ∀ x, (batchLoad B x : ℝ) ≤ pw N 700 := by
  classical
  filter_upwards [Interior.eventually_margins] with N hm
  intro U H E col hd hHU hUN hon _ hlarge hbal
  choose r hr using exists_spokes hm (hHU.trans hUN) hlarge hbal
  let Sp (i : Fin 3) := spokeEdges H (r i)
  let R := Finset.univ.biUnion Sp
  let A := E \ R
  let F := main A col
  have spec (i) {z x} (hz : z ∈ H) (hx : x ∈ r i z) := mem_candidates.mp ((hr i).sub z hz hx)
  have inR (i) : Sp i ⊆ R := Finset.subset_biUnion_of_mem Sp (Finset.mem_univ i)
  have sE (i) : Sp i ⊆ E := by
    intro e he; obtain ⟨z,hz,x,hx,rfl⟩ := mem_spokeEdges.mp he; exact (spec i hz hx).2.1
  have fA (i) : F i ⊆ A := Finset.filter_subset ..
  have free (i j) : Disjoint (F i) (Sp j) := Finset.sdiff_disjoint.mono (fA i) (inR j)
  have honA : On A (U ∪ H) := fun x y he => hon x y (Finset.mem_sdiff.mp he).1
  have solve (i : Fin 3) := one_color hd (on_main honA i) (hr i) (free i i)
  choose B hB using solve
  let all := Finset.univ.biUnion B
  have support (i) {b} (hb : b ∈ B i) : b.edges ⊆ F i ∪ Sp i :=
    (Finset.subset_biUnion_of_mem Batch.edges hb).trans (hB i).sub
  have apart {i j} (hn : i ≠ j) : Disjoint (F i ∪ Sp i) (F j ∪ Sp j) := by
    apply disjoint_four (main_pairwise A col hn) (free i j) (free j i).symm
    apply spokeEdges_disjoint hd (fun _ hz _ hx => (spec i hz hx).1)
    exact fun z hz => Finset.disjoint_left.mpr fun _ hx hy =>
      hn ((spec i hz hx).2.2.symm.trans (spec j hz hy).2.2)
  have good : Batches all U col := by
    constructor
    · intro b hb; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb; exact (hB i).good.valid b hi
    · intro b hb c hc hne
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hc
      by_cases h : i = j
      · subst j; exact (hB i).good.dj hi hj hne
      · exact (apart h).mono (support i hi) (support j hj)
  have subE : batchEdges all ⊆ E := by
    apply Finset.biUnion_subset.mpr
    intro b hb; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
    exact (support i hi).trans (Finset.union_subset ((fA i).trans Finset.sdiff_subset) (sE i))
  have keep : A ⊆ batchEdges all := by
    intro e he; let i := grade col e
    have hmem : e ∈ F i := Finset.mem_filter.mpr ⟨he,rfl⟩
    exact Finset.biUnion_subset_biUnion_of_subset_left Batch.edges (Finset.subset_biUnion_of_mem B
      (Finset.mem_univ i)) ((hB i).keep hmem)
  have unused : E \ batchEdges all ⊆ R := by
    intro e he; by_contra hn
    obtain ⟨hE,hb⟩ := Finset.mem_sdiff.mp he
    exact hb (keep (Finset.mem_sdiff.mpr ⟨hE,hn⟩))
  have nsp : R.card ≤ 12 * U.card := calc
    _ ≤ ∑ i, (Sp i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 3, 4 * H.card := Finset.sum_le_sum fun i _ => card_spokeEdges (hr i).four
    _ ≤ _ := by simp; omega
  have nbat : all.card ≤ 6 * U.card := calc
    _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin 3, (U ∪ H).card := Finset.sum_le_sum fun i _ => (hB i).count
    _ ≤ _ := by simp; have := Finset.card_union_le U H; omega
  have width (b) (hb : b ∈ all) : b.paths.length = 1 := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb; exact ((hB i).form b hi).1
  have calls_eq : batchCalls all = all.card := calc
    _ = ∑ _ ∈ all, 1 := Finset.sum_congr rfl width
    _ = _ := by simp
  refine ⟨all, E \ batchEdges all, good, Finset.union_sdiff_of_subset subE, Finset.disjoint_sdiff,
    (Finset.card_le_card unused).trans nsp, nbat, calls_eq ▸ nbat, width, ?_⟩
  have dj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
    intro i _ j _ hn; apply Finset.disjoint_left.mpr; intro b hi hj
    exact hn (((hB i).form b hi).2.symm.trans ((hB j).form b hj).2)
  intro x
  apply (Nat.cast_le.mpr ?_).trans hm.load
  calc
    batchLoad all x = ∑ i, batchLoad (B i) x := Finset.sum_biUnion dj
    _ ≤ ∑ _ : Fin 3, (2 + 2 * receiverCap N) := Finset.sum_le_sum fun i _ => (hB i).load x
    _ = _ := by simp

end EG
