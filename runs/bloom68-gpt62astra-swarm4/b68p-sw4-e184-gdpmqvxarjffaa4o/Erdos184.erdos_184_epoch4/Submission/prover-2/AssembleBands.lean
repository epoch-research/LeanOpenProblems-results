import Submission.AssemblyAPI
import Submission.PacketCost
import Submission.BandCounting

/-!
# Assembling covers across packet bands

The bands share `Z`, but not their clients. Removing all edges internal to `Z` before
applying `BandStep` lets us combine the returned graphs by edge-disjoint supremum.
-/

namespace Erdos184

universe u

open SimpleGraph

section ClientGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- On `A ∪ Z`, retain only internal client edges and client-to-`Z` spokes. -/
private def clientGraph (G : SimpleGraph V) (A Z : Finset V) : SimpleGraph V :=
  onVerts G (A ∪ Z) \ onVerts G Z

private theorem clientGraph_le (G : SimpleGraph V) (A Z : Finset V) : clientGraph G A Z ≤ G :=
  fun _ _ e ↦ onVerts_le G (A ∪ Z) e.1

private theorem clientGraph_adj_of_mem {A Z : Finset V} {x y : V}
    (hx : x ∈ A) (hxZ : x ∉ Z) (hy : y ∈ A ∪ Z) (e : G.Adj x y) :
    (clientGraph G A Z).Adj x y :=
  ⟨onVerts_adj.mpr ⟨e, Finset.mem_union_left Z hx, hy⟩,
    fun h ↦ hxZ (onVerts_adj.mp h).2.1⟩

open scoped Classical in
private theorem clientGraph_neighbors [Fintype V] {A Z : Finset V} {x : V}
    (hx : x ∈ A) (hxZ : x ∉ Z) :
    (clientGraph G A Z).neighborFinset x ∩ Z = G.neighborFinset x ∩ Z := by
  ext y
  simp only [Finset.mem_inter, mem_neighborFinset]
  exact ⟨fun ⟨e, hz⟩ ↦ ⟨clientGraph_le G A Z e, hz⟩,
    fun ⟨e, hz⟩ ↦ ⟨clientGraph_adj_of_mem hx hxZ (Finset.mem_union_right A hz) e, hz⟩⟩

private theorem clientGraph_disjoint {A B Z : Finset V} (hAB : Disjoint A B) :
    Disjoint (clientGraph G A Z) (clientGraph G B Z) := by
  -- A vertex available to both bands must be in Z. But no Z–Z edge is available.
  have shared {v : V} (ha : v ∈ A ∪ Z) (hb : v ∈ B ∪ Z) : v ∈ Z := by
    by_contra hv
    exact Finset.disjoint_left.mp hAB ((Finset.mem_union.mp ha).resolve_right hv)
      ((Finset.mem_union.mp hb).resolve_right hv)
  refine SimpleGraph.disjoint_left.mpr fun x y ha hb ↦ ?_
  obtain ⟨e, hAx, hAy⟩ := onVerts_adj.mp ha.1
  obtain ⟨_, hBx, hBy⟩ := onVerts_adj.mp hb.1
  exact ha.2 (onVerts_adj.mpr ⟨e, shared hAx hBx, shared hAy hBy⟩)

end ClientGraph

open scoped Classical in
/-- A one-band step covers all intra-packet edges for an arbitrarily indexed family.
The client cost is charged once per packet, and the extra costs sum to at most `12*b*|Z|`. -/
theorem BandStep.cover_family {D a b : ℕ} (step : BandStep.{u} D a b)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V))
    (Z : Finset V) (j : Finset V → ℕ)
    (hT : (T : Set (Finset V)).PairwiseDisjoint id)
    (hopt : ∀ Q ∈ T, Disjoint Q Z ∧ Q.card ≤ D * (2 ^ (j Q + 1)) ^ 99 ∧
      ∀ x ∈ Q, 4 * 2 ^ (100 * j Q) ≤ ((G.neighborFinset x) ∩ Z).card) :
    ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P (a * (∑ Q ∈ T, Q.card) + 12 * b * Z.card) ∧
      ∀ Q ∈ T, ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → P.Adj x y := by
  let J := T.image j
  let Ts (i : ℕ) := T.filter fun Q ↦ j Q = i
  let A (i : ℕ) := (Ts i).biUnion id
  let F (i : ℕ) := clientGraph G (A i) Z
  have hQA {i : ℕ} {Q : Finset V} (hQ : Q ∈ Ts i) : Q ⊆ A i :=
    Finset.subset_biUnion_of_mem id hQ
  have hA {i k : ℕ} (hik : i ≠ k) : Disjoint (A i) (A k) := by
    refine (Finset.disjoint_biUnion_left (Ts i) id (A k)).mpr fun Q hQ ↦ ?_
    refine (Finset.disjoint_biUnion_right Q (Ts k) id).mpr fun R hR ↦ ?_
    obtain ⟨hQT, hQi⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hRT, hRk⟩ := Finset.mem_filter.mp hR
    exact hT hQT hRT fun e ↦ hik (hQi.symm.trans ((congrArg j e).trans hRk))
  have localCover (i : ℕ) := step (F i) (Ts i) Z i (hT.subset (Finset.filter_subset ..)) (by
    intro Q hQ
    obtain ⟨hQT, hQi⟩ := Finset.mem_filter.mp hQ
    obtain ⟨hQZ, hsize, hdeg⟩ := hopt Q hQT
    rw [hQi] at hsize hdeg
    refine ⟨hQZ, hsize, fun x hx ↦ ?_⟩
    simpa only [F, clientGraph_neighbors (G := G) (hQA hQ hx) (Finset.disjoint_left.mp hQZ hx)]
      using hdeg x hx)
  choose P extra hPle hcost hextra hcover using localCover
  have hd : (J : Set ℕ).PairwiseDisjoint P := fun _ _ _ _ hik ↦
    (clientGraph_disjoint (G := G) (Z := Z) (hA hik)).mono (hPle _) (hPle _)
  refine ⟨J.sup P, Finset.sup_le (fun i _ ↦ (hPle i).trans (clientGraph_le G (A i) Z)), ?_, ?_⟩
  · apply (CostLE.finset_sup J hd (fun i _ ↦ hcost i)).mono
    have hsum : (∑ i ∈ J, ∑ Q ∈ Ts i, Q.card) = ∑ Q ∈ T, Q.card :=
      Finset.sum_fiberwise_of_maps_to (fun Q hQ ↦ Finset.mem_image_of_mem j hQ) Finset.card
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Nat.mul_assoc 12 b Z.card]
    exact Nat.add_le_add_left (sum_band_cost_le_on J (fun i _ ↦ hextra i)) _
  · intro Q hQ x hx y hy e
    have hQi : Q ∈ Ts (j Q) := Finset.mem_filter.mpr ⟨hQ, rfl⟩
    apply Finset.le_sup (f := P) (Finset.mem_image_of_mem j hQ)
    apply hcover (j Q) Q hQi x hx y hy
    exact clientGraph_adj_of_mem (hQA hQi hx) (Finset.disjoint_left.mp (hopt Q hQ).1 hx)
      (Finset.mem_union_left Z (hQA hQi hy)) e

end Erdos184
