import Submission.PoolCloseQuotient
import Submission.RoutingLoads

/-!
# Greedy linkage in one pool

Only internal visits are capped. A saturated vertex may still be a forced
endpoint, and all endpoint visits together cost at most the spoke load.
The two pools are routed independently: their internal edge sets are disjoint.
-/

namespace Erdos184.PoolClose

open SimpleGraph Pool CutDense Routing

variable {V I J : Type*} [DecidableEq V]

/-- Natural-number budgets for greedy routing. `n` bounds the number of
requests (and is the ambient support size), `k` counts the quotient cores,
`T` caps internal visits, and `F` bounds the number of saturated vertices. -/
structure Budget (n k R M B A T F : ℕ) : Prop where
  capacity : n * ((R + 3) * k) < T * (F + 1)
  local_room : F + R + 2 + 2 * (A + 2 * T) < M
  bridge_room : n * ((R + 3) * k) + n * (F + 2) < B

/-- Use `⌊nL/T⌋` as the saturation budget, where `L = (R+3)k`. -/
theorem Budget.of_div {n k R M B A T : ℕ} (hT : 0 < T)
    (hlocal : n * ((R + 3) * k) / T + R + 2 + 2 * (A + 2 * T) < M)
    (hbridge : n * ((R + 3) * k) + n * (n * ((R + 3) * k) / T + 2) < B) :
    Budget n k R M B A T (n * ((R + 3) * k) / T) :=
  ⟨Nat.lt_mul_div_succ _ hT, hlocal, hbridge⟩

/-- In the final linkage different requests may share vertices but not edges.
A coincident pair of destinations has an empty route. -/
structure IsLinkage [Fintype J] {G : SimpleGraph V} {x y : J → V} (W : Finset V)
    (L A T : ℕ) (P : ∀ j, G.Walk (x j) (y j)) : Prop where
  isPath : ∀ j, (P j).IsPath
  length_le : ∀ j, (P j).length ≤ L
  support_subset : ∀ j v, v ∈ (P j).support → v ∈ W
  edge_disjoint : Pairwise fun i j ↦ Disjoint (P i).edgeSet (P j).edgeSet
  internal_le : ∀ v, internalLoad Finset.univ P v ≤ T
  degree_le : ∀ s v, degreeIn (usedGraph Finset.univ P) s v ≤ A + 2 * T

private def usedEdges {G : SimpleGraph V} {x y : J → V} (D : Finset J)
    (P : ∀ j, G.Walk (x j) (y j)) : Finset (Sym2 V) :=
  D.biUnion (fun j ↦ (P j).edges.toFinset)

private theorem mem_usedEdges {G : SimpleGraph V} {x y : J → V} {D : Finset J}
    {P : ∀ j, G.Walk (x j) (y j)} {e : Sym2 V} :
    e ∈ usedEdges D P ↔ e ∈ (usedGraph D P).edgeSet := by
  rw [mem_edgeSet_usedGraph]
  simp only [usedEdges, Finset.mem_biUnion, List.mem_toFinset, Walk.mem_edgeSet]

private theorem usedEdges_card_le {G : SimpleGraph V} {x y : J → V} {D : Finset J}
    {P : ∀ j, G.Walk (x j) (y j)} {L : ℕ} (h : ∀ j ∈ D, (P j).length ≤ L) :
    (usedEdges D P).card ≤ D.card * L :=
  Finset.card_biUnion_le_card_mul _ _ _ (fun j hj ↦
    ((P j).edges.toFinset_card_le.trans_eq (P j).length_edges).trans (h j hj))

private structure PartialLinkage {G : SimpleGraph V} {x y : J → V} (W : Finset V)
    (L T : ℕ) (S : Finset J) (P : ∀ j, G.Walk (x j) (y j)) : Prop where
  isPath : ∀ j ∈ S, (P j).IsPath
  length_le : ∀ j ∈ S, (P j).length ≤ L
  support_subset : ∀ j ∈ S, ∀ v, v ∈ (P j).support → v ∈ W
  edge_disjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet
  internal_le : ∀ v, internalLoad S P v ≤ T

/-- Route at most `s.card` requests in a certified pool. The degree bound
includes forced endpoint incidences, but the saturation threshold counts
only internal visits. -/
theorem exists_pool_linkage [Fintype J] {G : SimpleGraph V} {s W : Finset V}
    {cluster : V → I} {Q : SimpleGraph I} {K : Finset I} {rank : V → V → ℕ}
    {R M B A T F : ℕ} (hc : LocalCertificate G s cluster W rank R M)
    (hq : QuotientCertificate G s cluster Q K W B) (h : Budget s.card K.card R M B A T F)
    (x y : J → V) (hJ : Fintype.card J ≤ s.card)
    (he : ∀ j, x j ∈ W ∧ y j ∈ W ∧ Q.Reachable (cluster (x j)) (cluster (y j)))
    (hload : ∀ v, endpointLoad Finset.univ x y v ≤ A) :
    ∃ P : ∀ j, G.Walk (x j) (y j), IsLinkage W ((R + 3) * K.card) A T P := by
  classical
  let L := (R + 3) * K.card
  have one (j : J) (U : SimpleGraph V) (E : Finset (Sym2 V)) (Z : Finset V) (hU : U ≤ G)
      (hE : ∀ e ∈ U.edgeSet, e ∈ E) (hEc : E.card ≤ s.card * L)
      (hZ : Z.card ≤ F) (hdeg : ∀ v, degreeIn U s v ≤ A + 2 * T)
      (hx : x j ∉ Z) (hy : y j ∉ Z) :
      ∃ p : G.Walk (x j) (y j), p.IsPath ∧ p.length ≤ L ∧
        (∀ v ∈ p.support, v ∈ W \ Z) ∧ Disjoint p.edgeSet U.edgeSet := by
    apply exists_quotient_path_avoiding hc hq hU hE hdeg _ _
      (Finset.mem_sdiff.mpr ⟨(he j).1, hx⟩) (Finset.mem_sdiff.mpr ⟨(he j).2.1, hy⟩) (he j).2.2
    · exact (by omega : Z.card + R + 2 + 2 * (A + 2 * T) ≤ F + R + 2 + 2 * (A + 2 * T)).trans_lt
        h.local_room
    · exact (add_le_add hEc (Nat.mul_le_mul_left _ (Nat.add_le_add_right hZ _))).trans_lt h.bridge_room
  have hpartial (S : Finset J) : ∃ P : ∀ j, G.Walk (x j) (y j), PartialLinkage W L T S P := by
    induction S using Finset.induction_on with
    | empty =>
      have hwalk (j : J) : Nonempty (G.Walk (x j) (y j)) := by
        obtain ⟨p, _⟩ := one j ⊥ ∅ ∅ bot_le (by simp) (by simp) (by simp)
          (by simp [degreeIn]) (by simp) (by simp)
        exact ⟨p⟩
      exact ⟨fun j ↦ Classical.choice (hwalk j), ⟨by simp, by simp, by simp, by simp,
        by simp [internalLoad]⟩⟩
    | @insert i S hi ih =>
      obtain ⟨P, hP⟩ := ih
      let U := usedGraph S P
      let sat := W.filter fun v ↦ T ≤ internalLoad S P v
      let Z := sat \ {x i, y i}
      have hS : S.card ≤ s.card := (Finset.card_le_univ S).trans hJ
      have hEc : (usedEdges S P).card ≤ s.card * L :=
        (usedEdges_card_le hP.length_le).trans (Nat.mul_le_mul_right _ hS)
      have hsatMul : T * sat.card ≤ s.card * L :=
        (mul_card_filter_internalLoad_le hP.length_le W T).trans (Nat.mul_le_mul_right _ hS)
      have hsat : sat.card ≤ F := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (hsatMul.trans_lt h.capacity))
      have hZ : Z.card ≤ F := (Finset.card_le_card Finset.sdiff_subset).trans hsat
      have hdeg (v : V) : degreeIn U s v ≤ A + 2 * T := by
        apply (degreeIn_usedGraph_le hP.isPath s v).trans
        exact add_le_add ((Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans (hload v))
          (Nat.mul_le_mul_left _ (hP.internal_le v))
      obtain ⟨p, hp, hplen, hpsup, hpdisj⟩ := one i U (usedEdges S P) Z
        (usedGraph_le S P) (fun _ he ↦ mem_usedEdges.mpr he) hEc hZ hdeg
        (by simp [Z]) (by simp [Z])
      let P' : ∀ j, G.Walk (x j) (y j) := Function.update P i p
      have hp' : P' i = p := Function.update_self _ _ _
      have hprev (j : J) (hj : j ∈ S) : P' j = P j := by
        have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
        exact Function.update_of_ne hji _ _
      have hd (j : J) (hj : j ∈ S) : Disjoint p.edgeSet (P j).edgeSet :=
        hpdisj.mono_right (fun _ he ↦ mem_edgeSet_usedGraph.mpr ⟨j, hj, he⟩)
      refine ⟨P', ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hp']
        · rw [hprev j hj]; exact hP.isPath j hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hp']
        · rw [hprev j hj]; exact hP.length_le j hj
      · intro j hj v hv
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hp'] at hv
          exact (Finset.mem_sdiff.mp (hpsup v hv)).1
        · rw [hprev j hj] at hv
          exact hP.support_subset j hj v hv
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with hji | hjS
        · subst j
          rcases Finset.mem_insert.mp hk with hki | hkS
          · exact (hjk hki.symm).elim
          · rw [hp', hprev k hkS]; exact hd k hkS
        · rcases Finset.mem_insert.mp hk with hki | hkS
          · subst k
            rw [hprev j hjS, hp']; exact (hd j hjS).symm
          · rw [hprev j hjS, hprev k hkS]; exact hP.edge_disjoint j hjS k hkS hjk
      · intro v
        have hsum : internalLoad (insert i S) P' v =
            (if v ∈ internalVertices p then 1 else 0) + internalLoad S P v := by
          unfold internalLoad
          rw [Finset.sum_insert hi, hp']
          congr 1
          exact Finset.sum_congr rfl (fun j hj ↦ by rw [hprev j hj])
        rw [hsum]
        by_cases hv : v ∈ internalVertices p
        · obtain ⟨hvs, hvx, hvy⟩ := (mem_internalVertices p).mp hv
          obtain ⟨hvW, hvZ⟩ := Finset.mem_sdiff.mp (hpsup v hvs)
          have hlt : internalLoad S P v < T := by
            apply lt_of_not_ge
            intro hcap
            exact hvZ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvW, hcap⟩, by simp [hvx, hvy]⟩)
          simpa [hv, Nat.add_comm] using Nat.succ_le_of_lt hlt
        · simpa [hv] using hP.internal_le v
  obtain ⟨P, hP⟩ := hpartial Finset.univ
  refine ⟨P, ⟨fun j ↦ hP.isPath j (Finset.mem_univ _), fun j ↦ hP.length_le j (Finset.mem_univ _),
    fun j ↦ hP.support_subset j (Finset.mem_univ _),
    fun {i j} ↦ hP.edge_disjoint i (Finset.mem_univ _) j (Finset.mem_univ _), hP.internal_le, ?_⟩⟩
  intro s' v
  exact (degreeIn_usedGraph_le hP.isPath s' v).trans
    (add_le_add (hload v) (Nat.mul_le_mul_left _ (hP.internal_le v)))

end Erdos184.PoolClose
