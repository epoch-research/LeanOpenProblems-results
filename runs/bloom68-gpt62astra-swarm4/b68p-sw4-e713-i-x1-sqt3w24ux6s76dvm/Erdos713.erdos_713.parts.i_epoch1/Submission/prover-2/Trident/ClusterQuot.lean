import Submission.Trident.ClusterDefs

/-! # Transferring graph counts through a complete-block quotient

A packing is counted without identifying its covered vertices with the whole
ambient type. Common neighbors lift in whole blocks, whereas an incomplete
block pair with an edge costs at least one row error in one of its orientations.
-/

namespace Trident.Descent.Packing
open Finset Fintype SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {k : ℕ} (P : Packing V k) (G : SimpleGraph V)

private theorem block_card (S : P.I) : S.val.card = k := P.size S.val S.property

private theorem block_disjoint {S T : P.I} (h : S ≠ T) : Disjoint S.val T.val :=
  P.sep S.property T.property (fun he => h (Subtype.ext he))

/-- A sum over the disjoint blocks is exactly a sum over the covered vertices. -/
private theorem sum_blocks (f : V → ℕ) :
    (∑ S : P.I, ∑ u ∈ S.val, f u) = ∑ u ∈ P.covered, f u :=
  (sum_coe_sort P.blocks (fun S => ∑ u ∈ S, f u)).trans (sum_biUnion P.sep).symm

private theorem sum_block_pairs (f : V → V → ℕ) :
    (∑ S : P.I, ∑ T : P.I, ∑ u ∈ S.val, ∑ v ∈ T.val, f u v) =
      ∑ u ∈ P.covered, ∑ v ∈ P.covered, f u v := by
  calc
    _ = ∑ S : P.I, ∑ u ∈ S.val, ∑ T : P.I, ∑ v ∈ T.val, f u v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp_rw [P.sum_blocks]

/-- The packing covers `k` vertices per block. -/
theorem card_covered : P.covered.card = k * P.blocks.card := by
  rw [covered, card_biUnion P.sep]
  exact (sum_const_nat P.size).trans (Nat.mul_comm _ _)

private theorem card_block_union (A : Finset P.I) :
    (A.biUnion Subtype.val).card = k * A.card := by
  have hd : (A : Set P.I).PairwiseDisjoint Subtype.val :=
    fun _ _ _ _ h => P.block_disjoint h
  rw [card_biUnion hd, sum_const_nat (fun S _ => P.block_card S), Nat.mul_comm]

/-- Choosing an equivalence from each sheet to its block gives a copy of
`blow k (P.quotient G)` in `G`; no condition on edges inside the blocks is needed. -/
theorem blow_quotient_isContained : blow k (P.quotient G) ⊑ G := by
  let e (S : P.I) : Fin k ≃ ↥S.val := (Finset.equivFinOfCardEq (P.block_card S)).symm
  let f (a : P.I × Fin k) : V := (e a.1 a.2).val
  refine ⟨{ toHom := ⟨f, ?_⟩, injective' := ?_ }⟩
  · intro a b h
    exact h.2 _ (e a.1 a.2).property _ (e b.1 b.2).property
  · rintro ⟨S, i⟩ ⟨T, j⟩ h
    change (e S i).val = (e T j).val at h
    have he : S = T := by
      by_contra hne
      exact disjoint_left.mp (P.block_disjoint hne) (e S i).property (h ▸ (e T j).property)
    subst T
    exact Prod.ext rfl ((e S).injective (Subtype.ext h))

/-- Each neighbor of a block supplies `k` distinct neighbors of each of its vertices. -/
theorem mul_degree_quotient_le {S : P.I} {u : V} (hu : u ∈ S.val) :
    k * (P.quotient G).degree S ≤ G.degree u := by
  let Q := P.quotient G
  calc
    _ = ((Q.neighborFinset S).biUnion Subtype.val).card :=
      (P.card_block_union (Q.neighborFinset S)).symm
    _ ≤ (G.neighborFinset u).card := by
      apply card_le_card
      intro v hv
      obtain ⟨T, hT, hv⟩ := mem_biUnion.mp hv
      exact (G.mem_neighborFinset u v).mpr (((Q.mem_neighborFinset S T).mp hT).2 _ hu _ hv)
    _ = G.degree u := G.card_neighborFinset_eq_degree u

/-- A uniform degree bound descends with a factor `k`. -/
theorem quotient_degree_bound {D : ℕ} (hmax : ∀ u, G.degree u ≤ D) (S : P.I) :
    k * (P.quotient G).degree S ≤ D := by
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < S.val.card by rw [P.block_card]; omega)
  exact (P.mul_degree_quotient_le G hu).trans (hmax u)

/-- In particular, maximum degree itself decreases by the same factor, including
when the quotient has no vertices. -/
theorem quotient_maxDegree_le : k * (P.quotient G).maxDegree ≤ G.maxDegree := by
  cases isEmpty_or_nonempty P.I
  · simp
  · obtain ⟨S, hS⟩ := (P.quotient G).exists_maximal_degree_vertex
    rw [hS]
    exact P.quotient_degree_bound G G.degree_le_maxDegree S

/-- Common neighbors also lift in disjoint groups of size `k`. -/
theorem mul_w_quotient_le {S T : P.I} {u v : V} (hu : u ∈ S.val) (hv : v ∈ T.val) :
    k * w (P.quotient G) S T ≤ w G u v := by
  calc
    _ = ((cn (P.quotient G) S T).biUnion Subtype.val).card :=
      (P.card_block_union (cn (P.quotient G) S T)).symm
    _ ≤ _ := by
      apply card_le_card
      intro z hz
      obtain ⟨B, hB, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hS, hT⟩ := mem_cn.mp hB
      exact mem_cn.mpr ⟨hS.2 _ hu _ hz, hT.2 _ hv _ hz⟩

private noncomputable def offExcess {W : Type*} [Fintype W] (t : ℕ) (H : SimpleGraph W)
    (x y : W) : ℕ := if x = y then 0 else w H x y - t

private theorem mul_offExcess_le {S T : P.I} {u v : V} (hu : u ∈ S.val) (hv : v ∈ T.val) :
    k * offExcess 1 (P.quotient G) S T ≤ offExcess k G u v := by
  by_cases he : S = T
  · simp [offExcess, he]
  have hne : u ≠ v := fun h => disjoint_left.mp (P.block_disjoint he) hu (h ▸ hv)
  simpa only [offExcess, if_neg he, if_neg hne, Nat.mul_sub, Nat.mul_one] using
    Nat.sub_le_sub_right (P.mul_w_quotient_le G hu hv) k

/-- The quotient's ordered off-diagonal excess costs at least `k³` times as
much in the ambient graph (two sheet labels and one common-neighbor block). -/
theorem quotient_excess_bound : k ^ 3 * excess 1 (P.quotient G) ≤ excess k G := by
  let Q := P.quotient G
  calc
    _ = ∑ S : P.I, ∑ T : P.I, ∑ _u ∈ S.val, ∑ _v ∈ T.val, k * offExcess 1 Q S T := by
      change k ^ 3 * (∑ S : P.I, ∑ T : P.I, offExcess 1 Q S T) = _
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, P.block_card, ← mul_sum]
      ring
    _ ≤ ∑ S : P.I, ∑ T : P.I, ∑ u ∈ S.val, ∑ v ∈ T.val, offExcess k G u v :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
        sum_le_sum fun _ hu => sum_le_sum fun _ hv => P.mul_offExcess_le G hu hv
    _ = ∑ u ∈ P.covered, ∑ v ∈ P.covered, offExcess k G u v := P.sum_block_pairs _
    _ ≤ ∑ u ∈ P.covered, ∑ v : V, offExcess k G u v :=
      sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)
    _ ≤ excess k G := sum_le_sum_of_subset (subset_univ _)

/- Volume: discard uncovered endpoints, then charge incomplete block pairs. -/

private noncomputable def arc {W : Type*} (H : SimpleGraph W) (u v : W) : ℕ :=
  if H.Adj u v then 1 else 0

private theorem sum_arc {W : Type*} [Fintype W] (H : SimpleGraph W) (u : W) :
    (∑ v : W, arc H u v) = H.degree u := by
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter]
  simp only [arc, sum_boole, Nat.cast_id]

/-- Number of oriented edges in `A × B`. -/
private noncomputable def arcs (A B : Finset V) : ℕ := ∑ u ∈ A, ∑ v ∈ B, arc G u v

private theorem arcs_univ_right (A : Finset V) : arcs G A univ = ∑ u ∈ A, G.degree u := by
  simp only [arcs, sum_arc]

omit [Fintype V] in
private theorem arcs_symm (A B : Finset V) : arcs G A B = arcs G B A := by
  unfold arcs
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [arc, G.adj_comm a b]

/-- Edges having at least one endpoint outside `C` cost at most two full degree sums there. -/
private theorem vol_le_arcs_add (C : Finset V) {D : ℕ} (hmax : ∀ u, G.degree u ≤ D) :
    vol G ≤ arcs G C C + 2 * (Fintype.card V - C.card) * D := by
  have split₁ : arcs G C univ = arcs G C C + arcs G C Cᶜ := by
    simp only [arcs, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => (sum_add_sum_compl C (arc G u)).symm
  have split₂ : vol G = arcs G C univ + arcs G Cᶜ univ := by
    simp only [vol, arcs_univ_right, sum_add_sum_compl]
  have hU : arcs G Cᶜ univ ≤ (Fintype.card V - C.card) * D := calc
    _ = ∑ u ∈ Cᶜ, G.degree u := arcs_univ_right G _
    _ ≤ ∑ _u ∈ Cᶜ, D := sum_le_sum fun u _ => hmax u
    _ = _ := by simp [card_compl]
  have hCU : arcs G C Cᶜ ≤ (Fintype.card V - C.card) * D := calc
    _ = arcs G Cᶜ C := arcs_symm G _ _
    _ ≤ arcs G Cᶜ univ := sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ C)
    _ ≤ _ := hU
  rw [split₂, split₁, Nat.mul_assoc 2]
  omega

/-- An edge out of the first block to a vertex not adjacent to that whole block. -/
private noncomputable def rowErrors (A B : Finset V) : ℕ :=
  ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v ∧ v ∉ core G A then 1 else 0

private theorem rowErrors_pos {A B : Finset V} {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (ha : G.Adj u v) (hn : v ∉ core G A) : 0 < rowErrors G A B := calc
  1 = (if G.Adj u v ∧ v ∉ core G A then (1 : ℕ) else 0) := (if_pos ⟨ha, hn⟩).symm
  _ ≤ ∑ z ∈ B, (if G.Adj u z ∧ z ∉ core G A then 1 else 0) :=
    single_le_sum_of_canonicallyOrdered (f := fun z => if G.Adj u z ∧ z ∉ core G A then 1 else 0) hv
  _ ≤ rowErrors G A B := single_le_sum_of_canonicallyOrdered
    (f := fun x => ∑ z ∈ B, if G.Adj x z ∧ z ∉ core G A then 1 else 0) hu

/-- If both orientations are error-free, a single edge forces first a full row, then a
complete block pair. This also rules out `S = T` by looplessness, without discarding loops
of the quotient separately. -/
private theorem full_or_rowError {S T : P.I} {u v : V} (hu : u ∈ S.val) (hv : v ∈ T.val)
    (ha : G.Adj u v) : (P.quotient G).Adj S T ∨
      0 < rowErrors G S.val T.val ∨ 0 < rowErrors G T.val S.val := by
  by_cases hst : 0 < rowErrors G S.val T.val
  · exact Or.inr (Or.inl hst)
  by_cases hts : 0 < rowErrors G T.val S.val
  · exact Or.inr (Or.inr hts)
  have huCore : u ∈ core G T.val := by
    by_contra hn
    exact hts (rowErrors_pos G hv hu ha.symm hn)
  have hfull : ∀ x ∈ S.val, ∀ y ∈ T.val, G.Adj x y := by
    intro x hx y hy
    have hay : G.Adj u y := ((mem_core G).mp huCore y hy).symm
    have hyCore : y ∈ core G S.val := by
      by_contra hn
      exact hst (rowErrors_pos G hu hy hay hn)
    exact (mem_core G).mp hyCore x hx
  refine Or.inl ⟨?_, hfull⟩
  rintro rfl
  exact (hfull u hu u hu).ne rfl

private theorem block_arcs_le (S T : P.I) : arcs G S.val T.val ≤
    k ^ 2 * arc (P.quotient G) S T + k ^ 2 * rowErrors G S.val T.val +
      k ^ 2 * rowErrors G T.val S.val := by
  by_cases hex : ∃ u ∈ S.val, ∃ v ∈ T.val, G.Adj u v
  · obtain ⟨u, hu, v, hv, ha⟩ := hex
    have hpos : 1 ≤ arc (P.quotient G) S T + rowErrors G S.val T.val + rowErrors G T.val S.val := by
      rcases P.full_or_rowError G hu hv ha with hq | hst | hts
      · simp only [arc, if_pos hq]; omega
      · omega
      · omega
    calc
      _ ≤ ∑ _u ∈ S.val, ∑ _v ∈ T.val, (1 : ℕ) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => by unfold arc; split <;> decide
      _ = k ^ 2 := by simp [P.block_card, pow_two]
      _ = k ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ k ^ 2 * (arc (P.quotient G) S T + rowErrors G S.val T.val + rowErrors G T.val S.val) :=
        Nat.mul_le_mul_left _ hpos
      _ = _ := by ring
  · have hz : arcs G S.val T.val = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      exact if_neg (fun ha => hex ⟨u, hu, v, hv, ha⟩)
    simp [hz]

/-- Each row spends at most `M` errors, since its block core is contained in its neighborhood. -/
private theorem rowErrors_sum_le {D M : ℕ} (hmax : ∀ u, G.degree u ≤ D)
    (hcore : ∀ A ∈ P.blocks, D ≤ (core G A).card + M) :
    (∑ S : P.I, ∑ T : P.I, rowErrors G S.val T.val) ≤ P.covered.card * M := by
  have hrow {S : P.I} {u : V} (hu : u ∈ S.val) :
      (∑ v ∈ P.covered, if G.Adj u v ∧ v ∉ core G S.val then 1 else 0) ≤ M := calc
    _ ≤ ∑ v : V, (if G.Adj u v ∧ v ∉ core G S.val then 1 else 0) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = (G.neighborFinset u \ core G S.val).card := by
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_neighborFinset]
    _ ≤ M := by
      have hsub : core G S.val ⊆ G.neighborFinset u := fun z hz =>
        (G.mem_neighborFinset u z).mpr ((mem_core G).mp hz u hu)
      rw [card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree]
      have := hmax u
      have := hcore S.val S.property
      omega
  calc
    _ = ∑ S : P.I, ∑ u ∈ S.val, ∑ T : P.I, ∑ v ∈ T.val,
          (if G.Adj u v ∧ v ∉ core G S.val then 1 else 0) := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ S : P.I, ∑ u ∈ S.val, ∑ v ∈ P.covered,
          (if G.Adj u v ∧ v ∉ core G S.val then 1 else 0) := by simp_rw [P.sum_blocks]
    _ ≤ ∑ S : P.I, ∑ _u ∈ S.val, M := sum_le_sum fun _ _ => sum_le_sum fun _ hu => hrow hu
    _ = _ := by rw [P.sum_blocks (fun _ => M)]; simp

private theorem arcs_covered_bound {D M : ℕ} (hmax : ∀ u, G.degree u ≤ D)
    (hcore : ∀ A ∈ P.blocks, D ≤ (core G A).card + M) :
    arcs G P.covered P.covered ≤ k ^ 2 * vol (P.quotient G) + 2 * k ^ 2 * P.covered.card * M := by
  let Q := P.quotient G
  let E (S T : P.I) := rowErrors G S.val T.val
  have hswap : (∑ S : P.I, ∑ T : P.I, E T S) = ∑ S : P.I, ∑ T : P.I, E S T := sum_comm
  calc
    _ = ∑ S : P.I, ∑ T : P.I, arcs G S.val T.val := (P.sum_block_pairs (arc G)).symm
    _ ≤ ∑ S : P.I, ∑ T : P.I, (k ^ 2 * arc Q S T + k ^ 2 * E S T + k ^ 2 * E T S) :=
      sum_le_sum fun S _ => sum_le_sum fun T _ => P.block_arcs_le G S T
    _ = k ^ 2 * vol Q + 2 * k ^ 2 * (∑ S : P.I, ∑ T : P.I, E S T) := by
      simp only [sum_add_distrib, ← mul_sum, hswap, sum_arc, vol]
      ring
    _ ≤ _ := by
      rw [Nat.mul_assoc (2 * k ^ 2) P.covered.card M]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (P.rowErrors_sum_le G hmax hcore)) _

/-- Lower bound on the volume retained by the quotient, with the row-error term
charged only to covered vertices. Degrees and volume count oriented edges. -/
theorem quotient_vol_bound_covered {D M : ℕ} (hmax : ∀ u, G.degree u ≤ D)
    (hcore : ∀ S ∈ P.blocks, D ≤ (core G S).card + M) :
    vol G ≤ k ^ 2 * vol (P.quotient G) + 2 * (Fintype.card V - P.covered.card) * D +
      2 * k ^ 2 * P.covered.card * M := by
  have := vol_le_arcs_add G P.covered hmax
  have := P.arcs_covered_bound G hmax hcore
  omega

/-- Ambient-order version of `quotient_vol_bound_covered`. -/
theorem quotient_vol_bound {D M : ℕ} (hmax : ∀ u, G.degree u ≤ D)
    (hcore : ∀ S ∈ P.blocks, D ≤ (core G S).card + M) :
    vol G ≤ k ^ 2 * vol (P.quotient G) + 2 * (Fintype.card V - P.covered.card) * D +
      2 * k ^ 2 * Fintype.card V * M := by
  apply (P.quotient_vol_bound_covered G hmax hcore).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right M
    (Nat.mul_le_mul_left _ (card_le_univ P.covered))) _

/-- Version for a hypothesis stated in terms of `SimpleGraph.maxDegree`. -/
theorem quotient_vol_bound_of_maxDegree {D M : ℕ} (hmax : G.maxDegree ≤ D)
    (hcore : ∀ S ∈ P.blocks, D ≤ (core G S).card + M) :
    vol G ≤ k ^ 2 * vol (P.quotient G) + 2 * (Fintype.card V - P.covered.card) * D +
      2 * k ^ 2 * Fintype.card V * M :=
  P.quotient_vol_bound G (fun u => (G.degree_le_maxDegree u).trans hmax) hcore

end Trident.Descent.Packing
