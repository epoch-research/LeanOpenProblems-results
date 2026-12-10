import Submission.Wire713.BallExtraction

/-!
# Quotient degrees and trimming vertices

The dense cells incident to a quotient vertex have disjoint target classes,
so their total edge count is bounded by the host degree sum on the source
class. The outer-ball certificate controls even the non-good vertices of that
class, giving `BallEstimates.quotient_degree_mul_le`.

`Trimming.remove_loss_le` bounds the loss of unordered edges when deleting any
given set. `Trimming.exists_induced_fin` returns an induced copy of prescribed
order, with the same loss bound.
-/

open Finset Erdos713.ClusterRounding
open scoped Classical

namespace Wire713
noncomputable section

variable {V : Type*} [Fintype V]

/-- Changing an adjacency row can increase its sum by at most the row distance. -/
theorem degree_le_degree_add_nDist (G : SimpleGraph V) (u v : V) :
    G.degree v ≤ G.degree u + nDist G u v := by
  have h : (G.neighborFinset v \ G.neighborFinset u).card ≤ nDist G u v := by
    rw [nDist, Finset.symmDiff_def]
    exact card_le_card subset_union_right
  have hc := card_le_card_sdiff_add_card (s := G.neighborFinset v) (t := G.neighborFinset u)
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

/-- Count edges from `A` into any selection of disjoint target classes. -/
private theorem sum_edgeCount_le_sum_degree (G : SimpleGraph V) {I : Type*} {C : I → Finset V}
    (hC : Pairwise fun i j ↦ Disjoint (C i) (C j)) (A : Finset V) (T : Finset I) :
    (∑ j ∈ T, edgeCount G A (C j)) ≤ ∑ x ∈ A, G.degree x := calc
  _ = edgeCount G A (T.biUnion C) := by
    simp only [edgeCount, G.interedges_biUnion_right]
    exact (card_biUnion fun _ _ _ _ hij ↦ G.interedges_disjoint_right A (hC hij)).symm
  _ ≤ edgeCount G A univ := card_le_card (G.interedges_mono Subset.rfl (subset_univ _))
  _ = _ := by simp [edgeCount_eq_sum, SimpleGraph.degree, G.neighborFinset_eq_filter]

namespace BallEstimates

variable {G : SimpleGraph V} {d s δ : ℝ} {good : Finset V} {h L U : ℕ}

/-- The center is good, so every vertex in its outer ball has controlled degree. -/
theorem cluster_degree_le (B : BallEstimates G d s δ good h L U) (P : Clusters G good h L U)
    (i : P.centers) {x : V} (hx : x ∈ P.C i) :
    (G.degree x : ℝ) ≤ (1 + δ ^ 2 + 12 * δ) * d := by
  have hdist := mem_ball.mp (P.outer i hx)
  have hn := (degree_le_degree_add_nDist G i x).trans (Nat.add_le_add_left hdist (G.degree i))
  have hr : (G.degree x : ℝ) ≤ (G.degree i : ℝ) + 2 * h := by exact_mod_cast hn
  linarith only [hr, B.radius_le, (B.degree_bounds i (P.centers_good i.prop)).2]

/-- Division-free degree estimate before substituting numerical bounds on `δ` and `η`. -/
theorem quotient_degree_weighted_le (B : BallEstimates G d s δ good h L U)
    (P : Clusters G good h L U) (η : ℝ) (i : P.centers) :
    ((quotient G P.C η).degree i : ℝ) * ((1 - η) * L) ≤ (1 + δ ^ 2 + 12 * δ) * d := by
  let Q := quotient G P.C η
  have cell (j : P.centers) (hj : j ∈ Q.neighborFinset i) :
      (1 - η) * (L : ℝ) * (P.C i).card ≤ (edgeCount G (P.C i) (P.C j) : ℝ) := by
    have hdense : 1 - η ≤ density G (P.C i) (P.C j) := ((Q.mem_neighborFinset i j).mp hj).2
    calc
      _ ≤ density G (P.C i) (P.C j) * (P.C j).card * (P.C i).card :=
        mul_le_mul_of_nonneg_right (mul_le_mul hdense (Nat.cast_le.mpr (P.lower j))
          (Nat.cast_nonneg _) (density_nonneg G _ _)) (Nat.cast_nonneg _)
      _ = _ := by rw [← mul_density]; ring
  change (Q.degree i : ℝ) * ((1 - η) * L) ≤ _
  apply le_of_mul_le_mul_right (a := ((P.C i).card : ℝ)) _ (Nat.cast_pos.mpr (P.nonempty i).card_pos)
  calc
    _ = ∑ _j ∈ Q.neighborFinset i, (1 - η) * (L : ℝ) * (P.C i).card := by simp [mul_assoc]
    _ ≤ ∑ j ∈ Q.neighborFinset i, (edgeCount G (P.C i) (P.C j) : ℝ) := sum_le_sum cell
    _ ≤ ∑ x ∈ P.C i, (G.degree x : ℝ) := by
      exact_mod_cast sum_edgeCount_le_sum_degree G P.disjoint (P.C i) (Q.neighborFinset i)
    _ ≤ ∑ _x ∈ P.C i, (1 + δ ^ 2 + 12 * δ) * d :=
      sum_le_sum fun _ hx ↦ B.cluster_degree_le P i hx
    _ = _ := by simp [mul_comm ((P.C i).card : ℝ)]

/-- Uniform bound on every degree of the ordinary dense quotient. No lower bound
on `η` is needed. -/
theorem quotient_degree_mul_le (B : BallEstimates G d s δ good h L U)
    (P : Clusters G good h L U) (hd : 0 < d) (hs : 0 < s) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100)
    {η : ℝ} (hη : η ≤ 1 / 10) (i : P.centers) : ((quotient G P.C η).degree i : ℝ) * s ≤ 3 * d := by
  have hL : (9 / 10 : ℝ) * s ≤ L := (mul_le_mul_of_nonneg_right
    (by linarith only [hδmax] : 9 / 10 ≤ 1 - 10 * δ) hs.le).trans B.lower_ge
  have hcost : 2 / 3 * s ≤ (1 - η) * (L : ℝ) := calc
    _ ≤ (9 / 10) * (9 / 10 * s) := by linarith only [hs]
    _ ≤ _ := mul_le_mul (by linarith only [hη]) hL (by positivity) (by linarith only [hη])
  have hrow : 1 + δ ^ 2 + 12 * δ ≤ 2 := by
    nlinarith only [hδmax, mul_le_mul_of_nonneg_left hδmax hδ.le]
  linarith only [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg ((quotient G P.C η).degree i)),
    B.quotient_degree_weighted_le P η i, mul_le_mul_of_nonneg_right hrow hd.le]

end BallEstimates

namespace Trimming

/-- An unordered edge not retained in the induced subgraph meets at least one
removed vertex. The degree sum may overcount edges with two removed endpoints. -/
theorem card_le_induce_add_degree_sum (G : SimpleGraph V) (S : Finset V) :
    G.edgeFinset.card ≤ (G.induce (S : Set V)).edgeFinset.card + ∑ v ∈ Sᶜ, G.degree v := by
  let lost := G.edgeFinset.filter fun e ↦ ¬ e.toFinset ⊆ S
  have hsub : lost ⊆ Sᶜ.biUnion (fun v ↦ G.incidenceFinset v) := by
    intro e he
    obtain ⟨heG, heS⟩ := mem_filter.mp he
    obtain ⟨v, hve, hvS⟩ := Finset.not_subset.mp heS
    exact mem_biUnion.mpr ⟨v, mem_compl.mpr hvS, (G.mem_incidenceFinset v e).mpr
      ⟨SimpleGraph.mem_edgeFinset.mp heG, Sym2.mem_toFinset.mp hve⟩⟩
  have hl : lost.card ≤ ∑ v ∈ Sᶜ, G.degree v := by
    simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
      (card_le_card hsub).trans card_biUnion_le
  calc
    _ = (G.induce (S : Set V)).edgeFinset.card + lost.card := by
      rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) S]
      exact (card_filter_add_card_filter_not _).symm
    _ ≤ _ := Nat.add_le_add_left hl _

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- Uniform trimming bound in either natural or real units (more generally, in
an ordered semiring). Only the deleted vertices need to satisfy the degree cap. -/
theorem card_le_induce_add_mul (G : SimpleGraph V) (S : Finset V) {D : R}
    (hD : ∀ v ∈ Sᶜ, (G.degree v : R) ≤ D) :
    (G.edgeFinset.card : R) ≤ ((G.induce (S : Set V)).edgeFinset.card : R) + (Sᶜ.card : R) * D := calc
  _ ≤ ((G.induce (S : Set V)).edgeFinset.card : R) + ∑ v ∈ Sᶜ, (G.degree v : R) := by
    simpa only [Nat.cast_add, Nat.cast_sum] using
      Nat.mono_cast (α := R) (card_le_induce_add_degree_sum G S)
  _ ≤ _ := add_le_add le_rfl (by simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hD)

/-- Deleting a given set `T` of vertices loses at most `|T| * D` unordered edges. -/
theorem remove_loss_le (G : SimpleGraph V) (T : Finset V) {D : ℕ} (hD : ∀ v, G.degree v ≤ D) :
    G.edgeFinset.card - (G.induce (↑Tᶜ : Set V)).edgeFinset.card ≤ T.card * D := by
  apply Nat.sub_le_iff_le_add'.mpr
  simpa only [compl_compl, Nat.cast_id] using card_le_induce_add_mul G Tᶜ (fun v _ ↦ hD v)

/-- Keep exactly `m` vertices with loss at most `(n - m) * D`, including `m = 0` and `m = n`. -/
theorem exists_induce_card (G : SimpleGraph V) {m : ℕ} (hm : m ≤ Fintype.card V)
    {D : R} (hD : ∀ v, (G.degree v : R) ≤ D) :
    ∃ S : Finset V, S.card = m ∧ (G.edgeFinset.card : R) ≤
      ((G.induce (S : Set V)).edgeFinset.card : R) + ((Fintype.card V - m : ℕ) : R) * D := by
  obtain ⟨S, _, hS⟩ :=
    exists_subset_card_eq (s := (univ : Finset V)) (by simpa only [card_univ] using hm)
  exact ⟨S, hS, by simpa only [card_compl, hS] using card_le_induce_add_mul G S (fun v _ ↦ hD v)⟩

/-- Relabel the trimmed induced subgraph onto `Fin m`. The returned embedding
both preserves and reflects adjacency. -/
theorem exists_induced_fin (G : SimpleGraph V) {m : ℕ} (hm : m ≤ Fintype.card V)
    {D : R} (hD : ∀ v, (G.degree v : R) ≤ D) :
    ∃ H : SimpleGraph (Fin m), Nonempty (H ↪g G) ∧
      (G.edgeFinset.card : R) ≤ (H.edgeFinset.card : R) + ((Fintype.card V - m : ℕ) : R) * D := by
  obtain ⟨S, hS, hE⟩ := exists_induce_card G hm hD
  obtain ⟨H, ⟨iso⟩⟩ : ∃ H : SimpleGraph (Fin m), Nonempty (G.induce (S : Set V) ≃g H) :=
    ⟨_, ⟨SimpleGraph.Iso.map (Finset.equivFinOfCardEq hS) _⟩⟩
  refine ⟨H, ⟨(SimpleGraph.Embedding.induce (S : Set V)).comp iso.symm.toEmbedding⟩, ?_⟩
  rwa [← iso.card_edgeFinset_eq]

end Trimming

end
end Wire713
