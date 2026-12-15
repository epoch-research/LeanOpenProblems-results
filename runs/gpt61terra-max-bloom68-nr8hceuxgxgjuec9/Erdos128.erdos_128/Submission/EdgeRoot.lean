import Submission.FractionalRounding
import Submission.LargeIndependence
import Submission.Flag7Certificate

/-!
# Edge-rooted fractional sparse halves

For two disjoint independent sets `A` and `B`, complete each to half mass by
placing a constant weight on their common complement `C`.  If `p + q = 1`, the
`q,p`-weighted mean of their edge costs is exactly `p*q` times the number of
edges other than the `A`--`B` edges.  Applied to the two neighborhoods of an
edge in a triangle-free graph, this is the finite edge-root argument.  If a
neighborhood is too large, or the remainder is empty, an independent half is
used instead, so the one-edge bound has no extra degree assumptions.

Averaging over oriented roots yields the exact-half fractional inequality
`β ≤ ρ/8 − C4/(12ρ)` in the finite step-graphon normalization. The flag-module
`C4` counts samples with replacement, and the proof explicitly includes
repeated vertices. A separate rounding theorem supplies a floor-half vertex
set; this distinction matters when the number of vertices is odd.

All edge costs count unordered edges.  No problem specification is imported.
-/

namespace EdgeRoot

open Finset FractionalRounding LargeIndependence
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- The vertices in neither of the two sets. -/
noncomputable def remainder (A B : Finset V) : Finset V := by
  classical
  exact (A ∪ B)ᶜ

/-- Edges with one endpoint in each of two vertex sets; this counts an edge
once when the sets are disjoint. -/
noncomputable def crossEdges (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  pairCount G A B

/-- The number of unordered edges. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

/-- The edge-root neighborhoods, made into finite sets. -/
noncomputable def neighborhood (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact G.neighborFinset v

@[simp] theorem mem_neighborhood (G : SimpleGraph V) (u v : V) :
    v ∈ neighborhood G u ↔ G.Adj u v := by
  classical
  simp [neighborhood]

/-- The three classes form a partition. -/
theorem partition_card (A B : Finset V) (hAB : Disjoint A B) :
    A.card + B.card + (remainder A B).card = Fintype.card V := by
  classical
  have h := Finset.card_compl_add_card (A ∪ B)
  rw [Finset.card_union_of_disjoint hAB] at h
  change (remainder A B).card + (A.card + B.card) = Fintype.card V at h
  omega

theorem disjoint_remainder_left (A B : Finset V) : Disjoint A (remainder A B) := by
  classical
  exact (disjoint_compl_right : Disjoint (A ∪ B) (A ∪ B)ᶜ).mono_left
    (Finset.subset_union_left)

theorem disjoint_remainder_right (A B : Finset V) : Disjoint B (remainder A B) := by
  classical
  exact (disjoint_compl_right : Disjoint (A ∪ B) (A ∪ B)ᶜ).mono_left
    (Finset.subset_union_right)

/-- The all-vertex ordered edge count is twice the ordinary edge count. -/
theorem twiceEdges_univ (G : SimpleGraph V) :
    twiceEdges G Finset.univ = 2 * edgeCount G := by
  classical
  have h := twiceEdges_eq_two_mul_induced G (Finset.univ : Finset V)
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.card_filter_edgeFinset_toFinset_subset (Finset.univ : Finset V)] at h
  simp only [Finset.subset_univ, Finset.filter_true] at h
  have hm : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  simpa only [hm] using h

/-- The exact decomposition of all edges across three vertex classes.  This
also proves that the cross-edge count cannot exceed the total edge count. -/
theorem edge_partition (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B) :
    2 * edgeCount G =
      twiceEdges G A + twiceEdges G B + twiceEdges G (remainder A B) +
      2 * (crossEdges G A B + crossEdges G A (remainder A B) +
        crossEdges G B (remainder A B)) := by
  classical
  have hdis : Disjoint (A ∪ B) (remainder A B) := by
    simpa [remainder] using
      (disjoint_compl_right : Disjoint (A ∪ B) (A ∪ B)ᶜ)
  have h := twiceEdges_union G (A ∪ B) (remainder A B) hdis
  have hu : (A ∪ B) ∪ remainder A B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, remainder, Finset.mem_compl, Finset.mem_univ]
    tauto
  rw [hu, twiceEdges_univ, twiceEdges_union G A B hAB,
    pairCount_union_left G A B (remainder A B) hAB] at h
  simp only [crossEdges]
  omega

theorem crossEdges_le (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B) :
    crossEdges G A B ≤ edgeCount G := by
  have h := edge_partition G A B hAB
  omega

/-- Edge decomposition when the two rooted classes are independent. -/
theorem independent_edge_partition (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) :
    2 * ((edgeCount G : ℝ) - crossEdges G A B) =
      (twiceEdges G (remainder A B) : ℝ) +
        2 * ((crossEdges G A (remainder A B) : ℝ) + crossEdges G B (remainder A B)) := by
  have h := edge_partition G A B hAB
  rw [twiceEdges_eq_zero_of_indep G A hA, twiceEdges_eq_zero_of_indep G B hB] at h
  simp only [Nat.zero_add] at h
  have hr : (2 : ℝ) * edgeCount G =
      (twiceEdges G (remainder A B) : ℝ) +
        2 * ((crossEdges G A B : ℝ) + crossEdges G A (remainder A B) +
          crossEdges G B (remainder A B)) := by exact_mod_cast h
  linarith

/-- Neighborhoods of the ends of a triangle-free edge are independent. -/
theorem neighborhood_independent (G : SimpleGraph V) (hG : G.CliqueFree 3) (v : V) :
    G.IsIndepSet (neighborhood G v : Set V) := by
  classical
  simpa [neighborhood, SimpleGraph.coe_neighborFinset] using
    G.isIndepSet_neighborSet_of_triangleFree hG v

/-- The two endpoint neighborhoods are disjoint because a common neighbor
would complete a triangle. -/
theorem neighborhoods_disjoint (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    Disjoint (neighborhood G u) (neighborhood G v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxu hxv
  have hux := (mem_neighborhood G u x).mp hxu
  have hvx := (mem_neighborhood G v x).mp hxv
  have hix := G.isIndepSet_neighborSet_of_triangleFree hG x
  exact hix hux.symm hvx.symm huv.ne huv

/-- The two weights and their exact weighted cost, for *any* disjoint
independent sets.  This identity does not require `p,q` to lie in `[0,1]`;
feasibility is established separately. -/
theorem weighted_twoLevel_cost (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) (p q : ℝ) (hpq : p + q = 1) :
    q * edgeCost G (twoLevelVector A (remainder A B) p) +
      p * edgeCost G (twoLevelVector B (remainder A B) q) =
    p * q * ((edgeCount G : ℝ) - crossEdges G A B) := by
  have hA0 := twiceEdges_eq_zero_of_indep G A hA
  have hB0 := twiceEdges_eq_zero_of_indep G B hB
  have h1 := twoLevelVector_orderedCost G A (remainder A B) p
  have h2 := twoLevelVector_orderedCost G B (remainder A B) q
  rw [orderedCost_eq_two_mul_edgeCost, hA0] at h1
  rw [orderedCost_eq_two_mul_edgeCost, hB0] at h2
  simp only [Nat.cast_zero, zero_add] at h1 h2
  change 2 * edgeCost G (twoLevelVector A (remainder A B) p) =
    2 * p * (crossEdges G A (remainder A B) : ℝ) +
      p ^ 2 * (twiceEdges G (remainder A B) : ℝ) at h1
  change 2 * edgeCost G (twoLevelVector B (remainder A B) q) =
    2 * q * (crossEdges G B (remainder A B) : ℝ) +
      q ^ 2 * (twiceEdges G (remainder A B) : ℝ) at h2
  have hsum : q * p ^ 2 + p * q ^ 2 = p * q := by
    calc
      _ = p * q * (p + q) := by ring
      _ = p * q := by rw [hpq]; ring
  have h1' := congrArg (fun x : ℝ => q * x) h1
  have h2' := congrArg (fun x : ℝ => p * x) h2
  have hpartition := independent_edge_partition G A B hAB hA hB
  have hscaled : 2 * (q * edgeCost G (twoLevelVector A (remainder A B) p) +
      p * edgeCost G (twoLevelVector B (remainder A B) q)) =
      p * q * ((twiceEdges G (remainder A B) : ℝ) +
        2 * ((crossEdges G A (remainder A B) : ℝ) + crossEdges G B (remainder A B))) := by
    calc
      _ = q * (2 * p * (crossEdges G A (remainder A B) : ℝ) +
              p ^ 2 * (twiceEdges G (remainder A B) : ℝ)) +
            p * (2 * q * (crossEdges G B (remainder A B) : ℝ) +
              q ^ 2 * (twiceEdges G (remainder A B) : ℝ)) := by
                nlinarith only [h1', h2']
      _ = 2 * p * q * ((crossEdges G A (remainder A B) : ℝ) +
            crossEdges G B (remainder A B)) +
          (q * p ^ 2 + p * q ^ 2) * (twiceEdges G (remainder A B) : ℝ) := by ring
      _ = _ := by rw [hsum]; ring
  rw [← hpartition] at hscaled
  nlinarith only [hscaled]


/-- The amount assigned to each vertex outside `A ∪ B` when completing `A`
to total mass `|V|/2`.  This formula is used only when the denominator is
positive; the general single-edge theorem treats the empty case separately. -/
noncomputable def leftFill (A B : Finset V) : ℝ :=
  ((Fintype.card V : ℝ) / 2 - A.card) / (remainder A B).card

/-- The analogous completion of `B`. -/
noncomputable def rightFill (A B : Finset V) : ℝ :=
  ((Fintype.card V : ℝ) / 2 - B.card) / (remainder A B).card

/-- When both sets fit into half the vertices and the remainder is nonempty,
the displayed fractions are nonnegative and sum to one. -/
theorem fill_parameters (A B : Finset V) (hAB : Disjoint A B)
    (hA : 2 * A.card ≤ Fintype.card V) (hB : 2 * B.card ≤ Fintype.card V)
    (hC : 0 < (remainder A B).card) :
    let p := leftFill A B
    let q := rightFill A B
    0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧
      p * (remainder A B).card = (Fintype.card V : ℝ) / 2 - A.card ∧
      q * (remainder A B).card = (Fintype.card V : ℝ) / 2 - B.card := by
  dsimp only
  have hc : (0 : ℝ) < (remainder A B).card := by exact_mod_cast hC
  have ha : (2 : ℝ) * A.card ≤ Fintype.card V := by exact_mod_cast hA
  have hb : (2 : ℝ) * B.card ≤ Fintype.card V := by exact_mod_cast hB
  have hcard : (A.card : ℝ) + B.card + (remainder A B).card = Fintype.card V := by
    exact_mod_cast partition_card A B hAB
  have hp : 0 ≤ leftFill A B := div_nonneg (by linarith) hc.le
  have hq : 0 ≤ rightFill A B := div_nonneg (by linarith) hc.le
  have hpc : leftFill A B * (remainder A B).card =
      (Fintype.card V : ℝ) / 2 - A.card := by
    exact div_mul_cancel₀ _ (ne_of_gt hc)
  have hqc : rightFill A B * (remainder A B).card =
      (Fintype.card V : ℝ) / 2 - B.card := by
    exact div_mul_cancel₀ _ (ne_of_gt hc)
  have hpq : leftFill A B + rightFill A B = 1 := by
    apply mul_right_cancel₀ (ne_of_gt hc)
    rw [add_mul, one_mul, hpc, hqc]
    linarith
  exact ⟨hp, hq, hpq, hpc, hqc⟩

/-- Feasibility and the precise weighted cost formula for the two explicitly
constructed half-vectors.  The last inequality is the `pq ≤ 1/4` bound. -/
theorem two_fractional_halves (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hAi : G.IsIndepSet (A : Set V))
    (hBi : G.IsIndepSet (B : Set V))
    (hA : 2 * A.card ≤ Fintype.card V) (hB : 2 * B.card ≤ Fintype.card V)
    (hC : 0 < (remainder A B).card) :
    let p := leftFill A B
    let q := rightFill A B
    let f := twoLevelVector A (remainder A B) p
    let g := twoLevelVector B (remainder A B) q
    (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) ∧ p + q = 1 ∧
    InUnitCube f ∧ InUnitCube g ∧
    (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
    (∑ x, g x) = (Fintype.card V : ℝ) / 2 ∧
    q * edgeCost G f + p * edgeCost G g =
      p * q * ((edgeCount G : ℝ) - crossEdges G A B) ∧
    p * q * ((edgeCount G : ℝ) - crossEdges G A B) ≤
      ((edgeCount G : ℝ) - crossEdges G A B) / 4 := by
  dsimp only
  obtain ⟨hp, hq, hpq, hpc, hqc⟩ := fill_parameters A B hAB hA hB hC
  have hp1 : leftFill A B ≤ 1 := by linarith
  have hq1 : rightFill A B ≤ 1 := by linarith
  have hf := twoLevelVector_cube A (remainder A B) (leftFill A B)
    (disjoint_remainder_left A B) ⟨hp, hp1⟩
  have hg := twoLevelVector_cube B (remainder A B) (rightFill A B)
    (disjoint_remainder_right A B) ⟨hq, hq1⟩
  have hf_sum : (∑ x, twoLevelVector A (remainder A B) (leftFill A B) x) =
      (Fintype.card V : ℝ) / 2 := by
    rw [twoLevelVector_sum, hpc]
    ring
  have hg_sum : (∑ x, twoLevelVector B (remainder A B) (rightFill A B) x) =
      (Fintype.card V : ℝ) / 2 := by
    rw [twoLevelVector_sum, hqc]
    ring
  have hexact := weighted_twoLevel_cost G A B hAB hAi hBi (leftFill A B) (rightFill A B) hpq
  have hcount : (crossEdges G A B : ℝ) ≤ edgeCount G := by
    exact_mod_cast crossEdges_le G A B hAB
  have hnonneg : 0 ≤ (edgeCount G : ℝ) - crossEdges G A B := by linarith
  have hpqbound : leftFill A B * rightFill A B ≤ 1 / 4 := by
    nlinarith [sq_nonneg (leftFill A B - rightFill A B), sq_nonneg (leftFill A B + rightFill A B)]
  have hbound := mul_le_mul_of_nonneg_right hpqbound hnonneg
  refine ⟨⟨hp, hp1⟩, ⟨hq, hq1⟩, hpq, hf, hg, hf_sum, hg_sum, hexact, ?_⟩
  linarith

/-- A convex combination of two real numbers is at least one of them. -/
theorem one_le_weighted_average {x y p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    x ≤ q * x + p * y ∨ y ≤ q * x + p * y := by
  by_cases hxy : x ≤ y
  · left
    have h := mul_nonneg hp (sub_nonneg.mpr hxy)
    have hunit := congrArg (fun t : ℝ => t * x) hpq
    nlinarith only [h, hunit]
  · right
    have h := mul_nonneg hq (sub_nonneg.mpr (le_of_not_ge hxy))
    have hunit := congrArg (fun t : ℝ => t * y) hpq
    nlinarith only [h, hunit]

/-- The cheaper of the two explicit half-vectors has cost at most the
weighted mean, and hence at most the exact `pq` expression. -/
theorem exists_fractional_half_le_weighted_cost (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hAi : G.IsIndepSet (A : Set V))
    (hBi : G.IsIndepSet (B : Set V))
    (hA : 2 * A.card ≤ Fintype.card V) (hB : 2 * B.card ≤ Fintype.card V)
    (hC : 0 < (remainder A B).card) :
    ∃ f : V → ℝ, InUnitCube f ∧
      (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      edgeCost G f ≤ leftFill A B * rightFill A B *
        ((edgeCount G : ℝ) - crossEdges G A B) := by
  obtain ⟨hp, hq, hpq, hf, hg, hfs, hgs, heq, hbound⟩ :=
    two_fractional_halves G A B hAB hAi hBi hA hB hC
  rcases one_le_weighted_average hp.1 hq.1 hpq
      (x := edgeCost G (twoLevelVector A (remainder A B) (leftFill A B)))
      (y := edgeCost G (twoLevelVector B (remainder A B) (rightFill A B))) with h | h
  · exact ⟨_, hf, hfs, heq ▸ h⟩
  · exact ⟨_, hg, hgs, heq ▸ h⟩


/-- Rounding the cheaper explicit vector gives a floor-half set with no more
than the exact `pq` cost, with no loss from odd order. -/
theorem exists_half_set_le_fill_cost (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hAi : G.IsIndepSet (A : Set V))
    (hBi : G.IsIndepSet (B : Set V))
    (hA : 2 * A.card ≤ Fintype.card V) (hB : 2 * B.card ≤ Fintype.card V)
    (hC : 0 < (remainder A B).card) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
        leftFill A B * rightFill A B * ((edgeCount G : ℝ) - crossEdges G A B) := by
  obtain ⟨f, hf, hsum, hcost⟩ :=
    exists_fractional_half_le_weighted_cost G A B hAB hAi hBi hA hB hC
  obtain ⟨S, hS, hbound⟩ := exists_half_set_cost_le G f hf hsum
  exact ⟨S, hS, hbound.trans hcost⟩

/-- A sufficiently large independent set already contains an independent
floor-half, including for odd numbers of vertices. -/
theorem exists_independent_half (G : SimpleGraph V) (A : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hsize : Fintype.card V / 2 ≤ A.card) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      (G.induce (S : Set V)).edgeSet.ncard = 0 := by
  classical
  obtain ⟨S, hSA, hcard⟩ := Finset.exists_subset_card_eq hsize
  have hi : G.IsIndepSet (S : Set V) := hA.mono (by simpa using hSA)
  have hz := twiceEdges_eq_zero_of_indep G S hi
  rw [twiceEdges_eq_two_mul_induced] at hz
  exact ⟨S, hcard, by omega⟩

/-- The rounded sparse-half inequality for two disjoint independent sets.
It includes the cases where one set is already at least half the vertices,
and where the third class is empty. -/
theorem independent_sets_sparse_half (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hAi : G.IsIndepSet (A : Set V))
    (hBi : G.IsIndepSet (B : Set V)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      4 * (G.induce (S : Set V)).edgeSet.ncard + crossEdges G A B ≤ edgeCount G := by
  have hcross := crossEdges_le G A B hAB
  by_cases ha : Fintype.card V ≤ 2 * A.card
  · obtain ⟨S, hS, hz⟩ := exists_independent_half G A hAi (by omega)
    exact ⟨S, hS, by rw [hz]; omega⟩
  by_cases hb : Fintype.card V ≤ 2 * B.card
  · obtain ⟨S, hS, hz⟩ := exists_independent_half G B hBi (by omega)
    exact ⟨S, hS, by rw [hz]; omega⟩
  have ha' : 2 * A.card ≤ Fintype.card V := by omega
  have hb' : 2 * B.card ≤ Fintype.card V := by omega
  have hc : 0 < (remainder A B).card := by
    have hcard := partition_card A B hAB
    omega
  obtain ⟨S, hS, hcost⟩ := exists_half_set_le_fill_cost G A B hAB hAi hBi ha' hb' hc
  obtain ⟨_, _, _, _, _, _, _, _, hbound⟩ :=
    two_fractional_halves G A B hAB hAi hBi ha' hb' hc
  have hreal : (4 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) +
      crossEdges G A B ≤ edgeCount G := by linarith
  exact ⟨S, hS, by exact_mod_cast hreal⟩

/-- **Edge-root sparse-half inequality.** For every edge `uv` in a finite
triangle-free graph there is a set of exactly `floor(n/2)` vertices with
`4 e(S) + e(N(u),N(v)) ≤ e(G)`.  The cross term counts each edge once. -/
theorem edge_sparse_half (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      4 * (G.induce (S : Set V)).edgeSet.ncard +
        crossEdges G (neighborhood G u) (neighborhood G v) ≤ edgeCount G := by
  exact independent_sets_sparse_half G (neighborhood G u) (neighborhood G v)
    (neighborhoods_disjoint G hG huv) (neighborhood_independent G hG u)
    (neighborhood_independent G hG v)


/-- Sum of the neighborhood cross-edge counts over *oriented* edges.  This is
the number of homomorphisms of one fixed labeled four-cycle, with repeated
vertices allowed.  Every genuine unordered four-cycle contributes eight,
but degenerate homomorphisms contribute as well. -/
noncomputable def rootedCrossSum (G : SimpleGraph V) : ℕ := by
  classical
  exact ∑ d : G.Dart, crossEdges G (neighborhood G d.fst) (neighborhood G d.snd)

/-- Averaging over all oriented edge roots in a division-free form.  The
selected root has cross count at least the average, so one and the same
floor-half set satisfies the displayed inequality. -/
theorem exists_half_set_le_edge_root_average (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      8 * edgeCount G * (G.induce (S : Set V)).edgeSet.ncard + rootedCrossSum G ≤
        2 * (edgeCount G) ^ 2 := by
  classical
  let c : G.Dart → ℕ := fun d =>
    crossEdges G (neighborhood G d.fst) (neighborhood G d.snd)
  have hm : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdcard : Fintype.card G.Dart = 2 * edgeCount G := by
    rw [G.dart_card_eq_twice_card_edges, hm]
  have hn : (Finset.univ : Finset G.Dart).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ, hdcard]
    omega
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G.Dart) c hn
  have hsum : rootedCrossSum G ≤ (2 * edgeCount G) * c d := by
    calc
      rootedCrossSum G = ∑ x : G.Dart, c x := rfl
      _ ≤ ∑ _x : G.Dart, c d := Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = (2 * edgeCount G) * c d := by simp [hdcard]
  obtain ⟨S, hS, hbound⟩ := edge_sparse_half G hG d.adj
  have hmul := Nat.mul_le_mul_left (2 * edgeCount G) hbound
  refine ⟨S, hS, ?_⟩
  dsimp [c] at hsum
  nlinarith only [hsum, hmul]


/-- Ordered edge density of the finite graphon associated with `G`. -/
noncomputable def edgeDensity (G : SimpleGraph V) : ℝ :=
  2 * (edgeCount G : ℝ) / (Fintype.card V : ℝ) ^ 2

/-- Induced four-cycle density: in a triangle-free graph the three possible
labeled cycle orientations contribute equally. The graphon normalization
samples all four positions independently, with replacement; repeated vertices
are included. The equality with the certificate's `C4` is proved below. -/
noncomputable def fourCycleDensity (G : SimpleGraph V) : ℝ :=
  3 * (rootedCrossSum G : ℝ) / (Fintype.card V : ℝ) ^ 4

/-- The induced edge count of a set normalized by `n²`. -/
noncomputable def halfCostDensity (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2

theorem card_pos_of_edgeCount_pos (G : SimpleGraph V) (hpos : 0 < edgeCount G) :
    0 < Fintype.card V := by
  classical
  have hm : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hd : 0 < Fintype.card G.Dart := by
    rw [G.dart_card_eq_twice_card_edges, ← hm]
    omega
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp hd
  exact Fintype.card_pos_iff.mpr ⟨d.fst⟩

/-- **Averaged edge-root bound.** The `C₄` convention is induced density,
so it is three times the density of one specified cyclic ordering. -/
theorem exists_half_set_density_le_edge_root (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      halfCostDensity G S ≤ edgeDensity G / 8 -
        fourCycleDensity G / (12 * edgeDensity G) := by
  obtain ⟨S, hS, hbound⟩ := exists_half_set_le_edge_root_average G hG hpos
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_edgeCount_pos G hpos
  have hm : (0 : ℝ) < edgeCount G := by exact_mod_cast hpos
  have hreal : (8 : ℝ) * edgeCount G * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) +
      rootedCrossSum G ≤ 2 * (edgeCount G : ℝ) ^ 2 := by exact_mod_cast hbound
  have hm8 : (0 : ℝ) < 8 * edgeCount G := by positivity
  have hdiv : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
      (2 * (edgeCount G : ℝ) ^ 2 - rootedCrossSum G) / (8 * edgeCount G) := by
    apply (le_div_iff₀ hm8).2
    nlinarith only [hreal]
  have hnormalized := div_le_div_of_nonneg_right hdiv (show (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 by positivity)
  have hformula :
      ((2 * (edgeCount G : ℝ) ^ 2 - rootedCrossSum G) / (8 * edgeCount G)) /
        (Fintype.card V : ℝ) ^ 2 = edgeDensity G / 8 -
          fourCycleDensity G / (12 * edgeDensity G) := by
    unfold edgeDensity fourCycleDensity
    field_simp [ne_of_gt hm, ne_of_gt hn]
    ring
  refine ⟨S, hS, ?_⟩
  change ((G.induce (S : Set V)).edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ^ 2 ≤ _
  simpa only [hformula] using hnormalized


/- ## Comparison with the seven-point certificate's density conventions -/

open FiniteFlagAlgebra FiniteFlagAlgebra.Flag7

/-- One specified cyclic ordering of four labeled sample positions. -/
def cycleOrientation (D : Configuration (Fin 4) Unit) : Prop :=
  D.edge 0 1 = true ∧ D.edge 0 2 = true ∧ D.edge 1 3 = true ∧ D.edge 2 3 = true

instance (D : Configuration (Fin 4) Unit) : Decidable (cycleOrientation D) := by
  unfold cycleOrientation
  infer_instance

/-- Indicator of that specified cyclic ordering. -/
def cycleOrientationIndicator (D : Configuration (Fin 4) Unit) : ℝ :=
  if cycleOrientation D then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A compact, kernel-checked six-bit calculation: on a triangle-free simple
four-position table, exactly one of the three possible cycle orientations is
present if and only if the table is an induced four-cycle. -/
theorem cycle_orientation_check : ∀ p : Encoded 4 Unit, (Encoded.decode p).TriangleFree →
    (if InducedIso cycle4 (Encoded.decode p) then (1 : ℕ) else 0) =
      (if cycleOrientation (Encoded.decode p) then 1 else 0) +
      (if cycleOrientation ((Encoded.decode p).pull (Equiv.swap 1 3)) then 1 else 0) +
      (if cycleOrientation ((Encoded.decode p).pull (Equiv.swap 2 3)) then 1 else 0) := by
  decide +kernel

/-- The six-bit check applies to every simple triangle-free table, including
pullbacks with repeated vertices. -/
theorem cycle_indicator_eq_orientations (D : Configuration (Fin 4) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) :
    inducedIndicator ℝ cycle4 D = cycleOrientationIndicator D +
      cycleOrientationIndicator (D.pull (Equiv.swap 1 3)) +
      cycleOrientationIndicator (D.pull (Equiv.swap 2 3)) := by
  have h := cycle_orientation_check (Encoded.encode D) (by simpa [Encoded.decode_encode D hs] using ht)
  rw [Encoded.decode_encode D hs] at h
  have hr := congrArg (fun x : ℕ => (x : ℝ)) h
  simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    inducedIndicator, cycleOrientationIndicator] using hr

/-- The seven-point module's induced C4 density is exactly three times one
cyclic orientation density.  This works for arbitrary weights, and sampling
is with replacement, so repeated vertices are not silently discarded. -/
theorem flagC4_eq_three_orientation_density (wt : V → ℝ)
    (H : Configuration V Unit) (hs : H.Simple) (ht : H.TriangleFree) :
    C4 wt H = 3 * density wt H cycleOrientationIndicator := by
  have hlocal : average wt (fun s : Fin 4 → V => inducedIndicator ℝ cycle4 (H.pull s)) =
      average wt (fun s : Fin 4 → V => cycleOrientationIndicator (H.pull s) +
        cycleOrientationIndicator ((H.pull s).pull (Equiv.swap 1 3)) +
        cycleOrientationIndicator ((H.pull s).pull (Equiv.swap 2 3))) := by
    apply average_congr
    intro s
    exact cycle_indicator_eq_orientations (H.pull s) (hs.pull s) (ht.pull s)
  change density wt H (inducedIndicator ℝ cycle4) = 3 * density wt H cycleOrientationIndicator
  change average wt (fun s : Fin 4 → V => inducedIndicator ℝ cycle4 (H.pull s)) = _
  rw [hlocal, average_add, average_add]
  change density wt H cycleOrientationIndicator +
    density wt H (fun D => cycleOrientationIndicator (D.pull (Equiv.swap 1 3))) +
    density wt H (fun D => cycleOrientationIndicator (D.pull (Equiv.swap 2 3))) = _
  rw [density_pull_perm, density_pull_perm]
  ring


open Classical in
/-- Reindex the dart sum as a sum over ordered vertex pairs. -/
theorem rootedCrossSum_as_ordered_sum (G : SimpleGraph V) :
    rootedCrossSum G = ∑ u : V, ∑ v : V,
      if G.Adj u v then crossEdges G (neighborhood G u) (neighborhood G v) else 0 := by
  classical
  let P : Finset (V × V) := Finset.univ.filter (fun uv : V × V => G.Adj uv.1 uv.2)
  have hbij : rootedCrossSum G =
      ∑ uv ∈ P, crossEdges G (neighborhood G uv.1) (neighborhood G uv.2) := by
    unfold rootedCrossSum
    apply Finset.sum_bij (fun d _ => d.toProd)
    · intro d hd
      simp [P]
    · intro d hd d' hd' heq
      exact SimpleGraph.Dart.ext d d' heq
    · intro uv huv
      have ha : G.Adj uv.1 uv.2 := (Finset.mem_filter.mp huv).2
      exact ⟨⟨uv, ha⟩, Finset.mem_univ _, rfl⟩
    · intro d hd
      rfl
  rw [hbij]
  unfold P
  rw [Finset.sum_filter, Fintype.sum_prod_type]

open Classical in
/-- Count the edges across two endpoint neighborhoods by ordered endpoints. -/
theorem cross_neighborhoods_as_sum (G : SimpleGraph V) (u v : V) :
    crossEdges G (neighborhood G u) (neighborhood G v) =
      ∑ x : V, ∑ y : V,
        if G.Adj u x ∧ G.Adj v y ∧ G.Adj x y then 1 else 0 := by
  classical
  have hu : neighborhood G u = Finset.univ.filter (G.Adj u) := by
    ext x
    simp
  have hv : neighborhood G v = Finset.univ.filter (G.Adj v) := by
    ext x
    simp
  simp only [crossEdges, pairCount, degreeIn, hu, hv, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hux : G.Adj u x
  · simp only [hux, if_true, true_and]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hvy : G.Adj v y <;> by_cases hxy : G.Adj x y <;> simp [hvy, hxy]
  · simp [hux]

/-- Four samples are equivalent to an ordered quadruple, with no injectivity
condition. -/
def fourTupleEquiv (V : Type*) : (Fin 4 → V) ≃ V × V × V × V where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c, d⟩
    rfl


open Classical in
/-- The rooted cross-edge sum counts all ordered four-samples having the four
edges of one fixed cycle orientation, including repeated samples (which in
this expression may contribute only if the adjacencies permit them). -/
theorem rootedCrossSum_eq_samples (G : SimpleGraph V) :
    rootedCrossSum G =
      ∑ s : Fin 4 → V, if cycleOrientation
        ((Configuration.ofSimpleGraph G (fun _ => ())).pull s) then 1 else 0 := by
  classical
  have hquad : rootedCrossSum G =
      ∑ u : V, ∑ v : V, ∑ x : V, ∑ y : V,
        if G.Adj u v ∧ G.Adj u x ∧ G.Adj v y ∧ G.Adj x y then 1 else 0 := by
    rw [rootedCrossSum_as_ordered_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases huv : G.Adj u v
    · simp only [huv, if_true, true_and]
      exact cross_neighborhoods_as_sum G u v
    · simp [huv]
  let F : V × V × V × V → ℕ := fun t =>
    if G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2.1 ∧ G.Adj t.2.1 t.2.2.2 ∧
      G.Adj t.2.2.1 t.2.2.2 then 1 else 0
  calc
    rootedCrossSum G = ∑ t : V × V × V × V, F t := by
      rw [hquad]
      simp only [Fintype.sum_prod_type, F]
    _ = ∑ s : Fin 4 → V, F (fourTupleEquiv V s) :=
      (Equiv.sum_comp (fourTupleEquiv V) F).symm
    _ = ∑ s : Fin 4 → V, if cycleOrientation
        ((Configuration.ofSimpleGraph G (fun _ => ())).pull s) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [F, fourTupleEquiv, cycleOrientation, Configuration.ofSimpleGraph,
        Configuration.pull_edge]

/-- Equal weights on the finite vertices. -/
noncomputable def uniformWeight (_ : V) : ℝ := (Fintype.card V : ℝ)⁻¹

open Classical in
/-- One labeled cycle orientation, evaluated at uniform vertex weights, is
the rooted count divided by `n⁴`.  No nonemptiness assumption is needed. -/
theorem uniform_orientation_density (G : SimpleGraph V) :
    density (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ()))
        cycleOrientationIndicator =
      (rootedCrossSum G : ℝ) / (Fintype.card V : ℝ) ^ 4 := by
  classical
  have hcount : (∑ s : Fin 4 → V, if cycleOrientation
        ((Configuration.ofSimpleGraph G (fun _ => ())).pull s) then (1 : ℝ) else 0) =
        (rootedCrossSum G : ℝ) := by
    have h := (rootedCrossSum_eq_samples G).symm
    exact_mod_cast h
  calc
    density (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ()))
        cycleOrientationIndicator =
        ∑ s : Fin 4 → V, ((Fintype.card V : ℝ)⁻¹) ^ 4 *
          (if cycleOrientation ((Configuration.ofSimpleGraph G (fun _ => ())).pull s)
            then (1 : ℝ) else 0) := by
      simp only [density, average, mapWeight, uniformWeight, cycleOrientationIndicator,
        Fin.prod_univ_four]
      simp only [pow_succ, pow_zero, one_mul]
      apply Finset.sum_congr ?_ ?_
      · ext s; simp
      · intro s hs; rfl
    _ = ((Fintype.card V : ℝ)⁻¹) ^ 4 * (rootedCrossSum G : ℝ) := by
      rw [← Finset.mul_sum, hcount]
    _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring

open Classical in
/-- The `C4` used in the seven-point SOS certificate is exactly the finite
`fourCycleDensity` above, for all triangle-free graphs, including empty
vertex types and repeated with-replacement samples. -/
theorem flagC4_eq_fourCycleDensity (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    C4 (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) =
      fourCycleDensity G := by
  classical
  rw [flagC4_eq_three_orientation_density _ _ (Configuration.ofSimpleGraph_simple G _)
    (Configuration.ofSimpleGraph_triangleFree G _ hG), uniform_orientation_density]
  unfold fourCycleDensity
  ring


/-- Uniform weights form a probability distribution on a nonempty finite
type. -/
theorem uniformWeight_sum (hn : 0 < Fintype.card V) :
    ∑ v : V, uniformWeight v = 1 := by
  classical
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  simp [uniformWeight, hn']

open Classical in
/-- The edge-density normalization agrees with the seven-point module. -/
theorem flagRho_eq_edgeDensity (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) =
      edgeDensity G := by
  classical
  have hm : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hd : Fintype.card G.Dart = 2 * edgeCount G := by
    rw [G.dart_card_eq_twice_card_edges, hm]
  have hord : (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℝ) else 0) =
      2 * (edgeCount G : ℝ) := by
    have h := sum_darts_eq_orderedCost G (fun _ => (1 : ℝ))
    simp only [orderedCost, mul_one] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hd,
      Nat.cast_mul, Nat.cast_ofNat] at h
    exact h.symm
  calc
    rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) =
        ∑ x : V, ∑ y : V, uniformWeight x * uniformWeight y *
          (if G.Adj x y then (1 : ℝ) else 0) :=
      rho_simpleGraph uniformWeight (uniformWeight_sum hn) G
    _ = ((Fintype.card V : ℝ)⁻¹) ^ 2 *
        (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℝ) else 0) := by
      simp only [uniformWeight, pow_two, Finset.mul_sum]
    _ = edgeDensity G := by
      rw [hord]
      unfold edgeDensity
      rw [div_eq_mul_inv, inv_pow]
      ring

open Classical in
/-- The averaged sparse-half bound, expressed directly in the `rho` and `C4`
conventions used by `Submission.Flag7Certificate`. -/
theorem exists_half_set_le_flag_densities (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      halfCostDensity G S ≤
        rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) / 8 -
          C4 (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) /
            (12 * rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ()))) := by
  rw [flagRho_eq_edgeDensity G (card_pos_of_edgeCount_pos G hpos),
    flagC4_eq_fourCycleDensity G hG]
  exact exists_half_set_density_le_edge_root G hG hpos


open Classical in
/-- The verified seven-point SOS certificate bounds the edge-root expression
by `1/50` plus explicit motif corrections. -/
theorem flag_root_bound_le_sos_correction (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    let wt : V → ℝ := uniformWeight
    let r := rho wt H
    r / 8 - C4 wt H / (12 * r) ≤ (1 : ℝ) / 50 + M4 wt H / (24 * r) +
      19 * (D1 wt H + D2 wt H + D3 wt H) / (960 * r) := by
  classical
  dsimp only
  let H := Configuration.ofSimpleGraph G (fun _ => ())
  let wt : V → ℝ := uniformWeight
  let r : ℝ := rho wt H
  have hcount : (0 : ℝ) < edgeCount G := by exact_mod_cast hpos
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast card_pos_of_edgeCount_pos G hpos
  have hr : 0 < r := by
    dsimp [r, H, wt]
    rw [flagRho_eq_edgeDensity G (card_pos_of_edgeCount_pos G hpos)]
    unfold edgeDensity
    positivity
  have hwt : ∀ v : V, 0 ≤ wt v := by
    intro v
    dsimp [wt, uniformWeight]
    positivity
  have hcert := FiniteFlagAlgebra.Flag7Certificate.weighted_triangle_free_19over80
    wt hwt (uniformWeight_sum (card_pos_of_edgeCount_pos G hpos)) G hG
  change (3 / 2 : ℝ) * r ^ 2 - (6 / 25) * r ≤
    C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) at hcert
  have hbase : (3 / 2 : ℝ) * r ^ 2 - (6 / 25) * r - (1 / 2) * M4 wt H -
      (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) ≤ C4 wt H := by linarith
  have hdiv := div_le_div_of_nonneg_right hbase (show (0 : ℝ) ≤ 12 * r by positivity)
  have halg : r / 8 - ((3 / 2 : ℝ) * r ^ 2 - (6 / 25) * r - (1 / 2) * M4 wt H -
      (19 / 80) * (D1 wt H + D2 wt H + D3 wt H)) / (12 * r) =
      (1 : ℝ) / 50 + M4 wt H / (24 * r) +
        19 * (D1 wt H + D2 wt H + D3 wt H) / (960 * r) := by
    field_simp [ne_of_gt hr]
    ring
  change r / 8 - C4 wt H / (12 * r) ≤ (1 : ℝ) / 50 + M4 wt H / (24 * r) +
    19 * (D1 wt H + D2 wt H + D3 wt H) / (960 * r)
  rw [← halg]
  linarith

open Classical in
/-- Combining the edge-root inequality with the verified seven-point SOS
certificate yields an explicit correction to `1/50`.  The motif terms on the
right are retained: they are not known here to vanish or be absorbable, so
this statement does **not** assert the full sparse-half conjecture. -/
theorem exists_half_set_le_sos_correction (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    let wt : V → ℝ := uniformWeight
    let r := rho wt H
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      halfCostDensity G S ≤ (1 : ℝ) / 50 + M4 wt H / (24 * r) +
        19 * (D1 wt H + D2 wt H + D3 wt H) / (960 * r) := by
  obtain ⟨S, hS, hbound⟩ := exists_half_set_le_flag_densities G hG hpos
  exact ⟨S, hS, hbound.trans (flag_root_bound_le_sos_correction G hG hpos)⟩


/- ### Exact-mass fractional version -/

/-- If an independent set has at least half the vertices, a constant weight
on it gives an exact half-mass vector of zero cost. -/
theorem independent_fractional_half (G : SimpleGraph V) (A : Finset V)
    (hAi : G.IsIndepSet (A : Set V)) (hA : Fintype.card V ≤ 2 * A.card) :
    ∃ f : V → ℝ, InUnitCube f ∧
      (∑ v, f v) = (Fintype.card V : ℝ) / 2 ∧ edgeCost G f = 0 := by
  classical
  by_cases hzero : A.card = 0
  · have hn : Fintype.card V = 0 := by omega
    refine ⟨fun _ => 0, ?_, ?_, edgeCost_zero G⟩
    · intro v; norm_num
    · simp [hn]
  · have hc : (0 : ℝ) < A.card := by
      exact_mod_cast (Nat.pos_of_ne_zero hzero)
    have hA' : (Fintype.card V : ℝ) ≤ 2 * A.card := by exact_mod_cast hA
    let t : ℝ := ((Fintype.card V : ℝ) / 2) / A.card
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_one hc).2
      linarith
    have htc : t * A.card = (Fintype.card V : ℝ) / 2 := by
      dsimp [t]
      exact div_mul_cancel₀ _ (ne_of_gt hc)
    refine ⟨twoLevelVector ∅ A t,
      twoLevelVector_cube ∅ A t (by simp) ⟨ht0, ht1⟩, ?_, ?_⟩
    · rw [twoLevelVector_sum, htc]
      simp
    · have h := twoLevelVector_orderedCost G ∅ A t
      rw [orderedCost_eq_two_mul_edgeCost, twiceEdges_eq_zero_of_indep G A hAi] at h
      simp [twiceEdges, pairCount] at h
      linarith

/-- Exact half-mass version of the disjoint-independent-set inequality,
including oversized independent sets and an empty remainder. -/
theorem independent_sets_fractional_half (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hAi : G.IsIndepSet (A : Set V))
    (hBi : G.IsIndepSet (B : Set V)) :
    ∃ f : V → ℝ, InUnitCube f ∧ (∑ v, f v) = (Fintype.card V : ℝ) / 2 ∧
      4 * edgeCost G f + crossEdges G A B ≤ edgeCount G := by
  have hcross : (crossEdges G A B : ℝ) ≤ edgeCount G := by
    exact_mod_cast crossEdges_le G A B hAB
  by_cases ha : Fintype.card V ≤ 2 * A.card
  · obtain ⟨f, hf, hsum, hzero⟩ := independent_fractional_half G A hAi ha
    exact ⟨f, hf, hsum, by rw [hzero]; linarith⟩
  by_cases hb : Fintype.card V ≤ 2 * B.card
  · obtain ⟨f, hf, hsum, hzero⟩ := independent_fractional_half G B hBi hb
    exact ⟨f, hf, hsum, by rw [hzero]; linarith⟩
  have ha' : 2 * A.card ≤ Fintype.card V := by omega
  have hb' : 2 * B.card ≤ Fintype.card V := by omega
  have hc : 0 < (remainder A B).card := by
    have hcard := partition_card A B hAB
    omega
  obtain ⟨f, hf, hsum, hcost⟩ :=
    exists_fractional_half_le_weighted_cost G A B hAB hAi hBi ha' hb' hc
  obtain ⟨_, _, _, _, _, _, _, _, hbound⟩ :=
    two_fractional_halves G A B hAB hAi hBi ha' hb' hc
  exact ⟨f, hf, hsum, by linarith⟩

/-- Every edge gives an exact half-mass fractional vector satisfying the
edge-root bound. -/
theorem edge_fractional_half (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    ∃ f : V → ℝ, InUnitCube f ∧ (∑ x, f x) = (Fintype.card V : ℝ) / 2 ∧
      4 * edgeCost G f + crossEdges G (neighborhood G u) (neighborhood G v) ≤
        edgeCount G := by
  exact independent_sets_fractional_half G _ _ (neighborhoods_disjoint G hG huv)
    (neighborhood_independent G hG u) (neighborhood_independent G hG v)


/-- Averaging the exact-half vectors over oriented roots, without any
rounding or parity loss. -/
theorem exists_fractional_half_le_edge_root_average (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    ∃ f : V → ℝ, InUnitCube f ∧ (∑ v, f v) = (Fintype.card V : ℝ) / 2 ∧
      8 * (edgeCount G : ℝ) * edgeCost G f + rootedCrossSum G ≤
        2 * (edgeCount G : ℝ) ^ 2 := by
  classical
  let c : G.Dart → ℕ := fun d =>
    crossEdges G (neighborhood G d.fst) (neighborhood G d.snd)
  have hm : edgeCount G = G.edgeFinset.card := by
    rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdcard : Fintype.card G.Dart = 2 * edgeCount G := by
    rw [G.dart_card_eq_twice_card_edges, hm]
  have hn : (Finset.univ : Finset G.Dart).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ, hdcard]
    omega
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G.Dart) c hn
  have hsum : rootedCrossSum G ≤ (2 * edgeCount G) * c d := by
    calc
      rootedCrossSum G = ∑ x : G.Dart, c x := rfl
      _ ≤ ∑ _x : G.Dart, c d := Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = (2 * edgeCount G) * c d := by simp [hdcard]
  have hsum' : (rootedCrossSum G : ℝ) ≤ 2 * (edgeCount G : ℝ) * c d := by
    exact_mod_cast hsum
  obtain ⟨f, hf, hfsum, hbound⟩ := edge_fractional_half G hG d.adj
  have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ 2 * edgeCount G by positivity)
  refine ⟨f, hf, hfsum, ?_⟩
  dsimp [c] at hsum'
  nlinarith only [hsum', hmul]

/-- The normalized unordered-edge cost of a fractional vertex vector. -/
noncomputable def fractionalCostDensity (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  edgeCost G f / (Fintype.card V : ℝ) ^ 2

/-- The exact half-mass fractional optimum, using unordered-edge
normalization (the finite step-graphon formula). For odd `n` this is not
replaced by the floor-half cost. -/
noncomputable def fractionalBeta (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ f : V → ℝ, InUnitCube f ∧
    (∑ v, f v) = (Fintype.card V : ℝ) / 2 ∧ t = fractionalCostDensity G f}

/-- Any feasible half-vector bounds the fractional optimum from above. -/
theorem fractionalBeta_le_cost (G : SimpleGraph V) (f : V → ℝ)
    (hf : InUnitCube f) (hsum : (∑ v, f v) = (Fintype.card V : ℝ) / 2) :
    fractionalBeta G ≤ fractionalCostDensity G f := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro t ⟨g, hg, hgs, rfl⟩
    unfold fractionalCostDensity
    exact div_nonneg (edgeCost_nonneg G g (fun v => (hg v).1)) (sq_nonneg _)
  · exact ⟨f, hf, hsum, rfl⟩

/-- The exact-half *fractional* density version of the averaged edge-root
inequality. This directly applies to finite step graphons, also for odd `n`. -/
theorem exists_fractional_half_le_edge_root_density (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    ∃ f : V → ℝ, InUnitCube f ∧ (∑ v, f v) = (Fintype.card V : ℝ) / 2 ∧
      fractionalCostDensity G f ≤ edgeDensity G / 8 -
        fourCycleDensity G / (12 * edgeDensity G) := by
  obtain ⟨f, hf, hsum, hbound⟩ := exists_fractional_half_le_edge_root_average G hG hpos
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_edgeCount_pos G hpos
  have hm : (0 : ℝ) < edgeCount G := by exact_mod_cast hpos
  have hm8 : (0 : ℝ) < 8 * edgeCount G := by positivity
  have hdiv : edgeCost G f ≤
      (2 * (edgeCount G : ℝ) ^ 2 - rootedCrossSum G) / (8 * edgeCount G) := by
    apply (le_div_iff₀ hm8).2
    nlinarith only [hbound]
  have hnormalized := div_le_div_of_nonneg_right hdiv
    (show (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 by positivity)
  have hformula :
      ((2 * (edgeCount G : ℝ) ^ 2 - rootedCrossSum G) / (8 * edgeCount G)) /
        (Fintype.card V : ℝ) ^ 2 = edgeDensity G / 8 -
          fourCycleDensity G / (12 * edgeDensity G) := by
    unfold edgeDensity fourCycleDensity
    field_simp [ne_of_gt hm, ne_of_gt hn]
    ring
  refine ⟨f, hf, hsum, ?_⟩
  change edgeCost G f / (Fintype.card V : ℝ) ^ 2 ≤ _
  simpa only [hformula] using hnormalized

open Classical in
/-- **Fractional edge-root inequality in the SOS conventions.** Here `beta`
is the exact half-mass optimum and `C4` is the induced with-replacement
four-cycle density. -/
theorem fractionalBeta_le_flag_densities (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    fractionalBeta G ≤
      rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) / 8 -
        C4 (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) /
          (12 * rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ()))) := by
  rw [flagRho_eq_edgeDensity G (card_pos_of_edgeCount_pos G hpos),
    flagC4_eq_fourCycleDensity G hG]
  obtain ⟨f, hf, hsum, hbound⟩ := exists_fractional_half_le_edge_root_density G hG hpos
  exact (fractionalBeta_le_cost G f hf hsum).trans hbound


open Classical in
/-- The SOS certificate plus the fractional edge-root inequality, with all
remaining nonnegative motif corrections kept explicit. -/
theorem fractionalBeta_le_sos_correction (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hpos : 0 < edgeCount G) :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    let wt : V → ℝ := uniformWeight
    let r := rho wt H
    fractionalBeta G ≤ (1 : ℝ) / 50 + M4 wt H / (24 * r) +
      19 * (D1 wt H + D2 wt H + D3 wt H) / (960 * r) := by
  exact (fractionalBeta_le_flag_densities G hG hpos).trans
    (flag_root_bound_le_sos_correction G hG hpos)



/-- The constant one-half vector is feasible, even on the empty vertex type. -/
theorem constant_half_feasible :
    InUnitCube (fun _ : V => (1 / 2 : ℝ)) ∧
      (∑ _v : V, (1 / 2 : ℝ)) = (Fintype.card V : ℝ) / 2 := by
  constructor
  · intro v
    norm_num
  · simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The fractional optimum is always nonnegative. -/
theorem fractionalBeta_nonneg (G : SimpleGraph V) : 0 ≤ fractionalBeta G := by
  unfold fractionalBeta
  apply Real.sInf_nonneg
  rintro t ⟨f, hf, hsum, rfl⟩
  unfold fractionalCostDensity
  exact div_nonneg (edgeCost_nonneg G f (fun v => (hf v).1)) (sq_nonneg _)

/-- With no edges the fractional optimum is zero, including when `V` is empty. -/
theorem fractionalBeta_eq_zero_of_edgeCount_eq_zero (G : SimpleGraph V)
    (hzero : edgeCount G = 0) : fractionalBeta G = 0 := by
  classical
  have hempty : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
  have hcost := edgeCost_eq_zero_of_edgeSet_empty G (fun _ => (1 / 2 : ℝ)) hempty
  have hupper := fractionalBeta_le_cost G (fun _ => (1 / 2 : ℝ))
    constant_half_feasible.1 constant_half_feasible.2
  rw [fractionalCostDensity, hcost, zero_div] at hupper
  exact le_antisymm hupper (fractionalBeta_nonneg G)

open Classical in
/-- The same beta inequality for all finite triangle-free graphs.  For the
edgeless case, Lean's division convention makes the displayed `0/0` term zero;
`fractionalBeta_eq_zero_of_edgeCount_eq_zero` states the substantive fact. -/
theorem fractionalBeta_le_flag_densities_all (G : SimpleGraph V)
    (hG : G.CliqueFree 3) :
    fractionalBeta G ≤
      rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) / 8 -
        C4 (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ())) /
          (12 * rho (uniformWeight : V → ℝ) (Configuration.ofSimpleGraph G (fun _ => ()))) := by
  classical
  by_cases hpos : 0 < edgeCount G
  · exact fractionalBeta_le_flag_densities G hG hpos
  · have hm : edgeCount G = 0 := Nat.eq_zero_of_not_pos hpos
    have hbeta := fractionalBeta_eq_zero_of_edgeCount_eq_zero G hm
    have hempty : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm
    have hbot : G = ⊥ := SimpleGraph.edgeSet_eq_empty.mp hempty
    have hrho : rho (uniformWeight : V → ℝ)
        (Configuration.ofSimpleGraph G (fun _ => ())) = 0 := by
      rw [hbot]
      simp [rho, density, average, edgeIndicator, Configuration.pull,
        Configuration.ofSimpleGraph]
    rw [hbeta, hrho]
    norm_num

/- ## Small-graph normalization checks -/

namespace Sanity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The two-vertex graph has nonzero C4 *homomorphism* count: its two rooted
samples alternate between its endpoints. This checks that repeated samples
are counted, as required for the flag density. -/
theorem twoVertex_rootedCrossSum : rootedCrossSum (⊤ : SimpleGraph (Fin 2)) = 2 := by
  classical
  rw [rootedCrossSum_as_ordered_sum]
  simp only [cross_neighborhoods_as_sum, Fin.sum_univ_two, SimpleGraph.top_adj]
  norm_num

theorem twoVertex_edgeCount : edgeCount (⊤ : SimpleGraph (Fin 2)) = 1 := by
  classical
  rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  decide +kernel

theorem twoVertex_cycleDensity : fourCycleDensity (⊤ : SimpleGraph (Fin 2)) = 3 / 8 := by
  unfold fourCycleDensity
  rw [twoVertex_rootedCrossSum]
  norm_num

/-- A fully decidable ordered-pair computation for the five-cycle. -/
private theorem fiveCycle_ordered_calculation :
    (∑ u : Fin 5, ∑ v : Fin 5, if (SimpleGraph.cycleGraph 5).Adj u v then
      ∑ x : Fin 5, ∑ y : Fin 5, if (SimpleGraph.cycleGraph 5).Adj u x ∧
        (SimpleGraph.cycleGraph 5).Adj v y ∧ (SimpleGraph.cycleGraph 5).Adj x y then
          (1 : ℕ) else 0
      else 0) = 30 := by
  decide +kernel

theorem fiveCycle_rootedCrossSum : rootedCrossSum (SimpleGraph.cycleGraph 5) = 30 := by
  rw [rootedCrossSum_as_ordered_sum]
  simp_rw [cross_neighborhoods_as_sum]
  convert fiveCycle_ordered_calculation using 1
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs
  · apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    split_ifs <;> rfl
  · rfl

theorem fiveCycle_edgeCount : edgeCount (SimpleGraph.cycleGraph 5) = 5 := by
  classical
  rw [edgeCount, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  decide +kernel

theorem fiveCycle_triangleFree : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
  apply SimpleGraph.cliqueFinset_eq_empty_iff.mp
  decide +kernel

/-- On the five-cycle the edge-root expression is exactly `1/50`. -/
theorem fiveCycle_root_bound :
    edgeDensity (SimpleGraph.cycleGraph 5) / 8 -
      fourCycleDensity (SimpleGraph.cycleGraph 5) /
        (12 * edgeDensity (SimpleGraph.cycleGraph 5)) = 1 / 50 := by
  unfold edgeDensity fourCycleDensity
  rw [fiveCycle_rootedCrossSum, fiveCycle_edgeCount]
  norm_num

/-- In particular, the exact-mass fractional theorem applies in odd order. -/
theorem fiveCycle_fractionalBeta_le :
    fractionalBeta (SimpleGraph.cycleGraph 5) ≤ 1 / 50 := by
  have hpos : 0 < edgeCount (SimpleGraph.cycleGraph 5) := by
    rw [fiveCycle_edgeCount]
    decide
  have h := fractionalBeta_le_flag_densities (SimpleGraph.cycleGraph 5) fiveCycle_triangleFree hpos
  rw [flagRho_eq_edgeDensity _ (by decide), flagC4_eq_fourCycleDensity _ fiveCycle_triangleFree,
    fiveCycle_root_bound] at h
  exact h

end Sanity

end EdgeRoot

#print axioms EdgeRoot.weighted_twoLevel_cost
#print axioms EdgeRoot.two_fractional_halves
#print axioms EdgeRoot.exists_half_set_le_fill_cost
#print axioms EdgeRoot.edge_sparse_half
#print axioms EdgeRoot.exists_half_set_le_edge_root_average
#print axioms EdgeRoot.cycle_indicator_eq_orientations
#print axioms EdgeRoot.flagC4_eq_fourCycleDensity
#print axioms EdgeRoot.flagRho_eq_edgeDensity
#print axioms EdgeRoot.exists_half_set_le_flag_densities
#print axioms EdgeRoot.exists_half_set_le_sos_correction
#print axioms EdgeRoot.edge_fractional_half
#print axioms EdgeRoot.exists_fractional_half_le_edge_root_average
#print axioms EdgeRoot.fractionalBeta_le_flag_densities
#print axioms EdgeRoot.fractionalBeta_le_sos_correction
#print axioms EdgeRoot.Sanity.twoVertex_cycleDensity
#print axioms EdgeRoot.Sanity.fiveCycle_fractionalBeta_le
#print axioms EdgeRoot.fractionalBeta_le_flag_densities_all
