import Submission.RouteMany

/-!
# Routing with a length-only saturation allowance

Only *interior* vertices use transit capacity. Removing the initial vertex
from the support saves one vertex per job in the saturation count. The
same-batch deletion still counts whole supports, including both endpoints.
-/

namespace EG.RouteMany
open Finset SimpleGraph

variable {V C ι : Type*} [DecidableEq V] {G : SimpleGraph V} {job : ι → RouteJob V C}

/-- This does not require a simple walk, distinct endpoints, or positive length. -/
theorem interior_card_le_length {x y : V} (q : G.Walk x y) : (interior q).card ≤ q.length := by
  calc
    _ ≤ (q.support.toFinset.erase x).card := card_le_card fun _ hv =>
      mem_erase.mpr ⟨(mem_interior.mp hv).2.1, List.mem_toFinset.mpr (mem_interior.mp hv).1⟩
    _ = q.support.toFinset.card - 1 := card_erase_of_mem (List.mem_toFinset.mpr q.start_mem_support)
    _ ≤ _ := by have := q.support.toFinset_card_le.trans_eq q.length_support; omega

/-- Charge `Λ` visits at each saturated vertex against the lengths of the actual walks. -/
theorem saturated_card_sharp (S : Finset V) (A : Finset ι) (p : Paths G job) {Λ L : ℕ}
    (hΛ : 0 < Λ) (hL : ∀ i ∈ A, (p i).length ≤ L) :
    (saturated S A p Λ).card ≤ A.card * L / Λ := by
  let Q := saturated S A p Λ
  apply (Nat.le_div_iff_mul_le hΛ).mpr
  calc
    _ = ∑ _v ∈ Q, Λ := by simp [Q]
    _ ≤ ∑ v ∈ Q, load A p v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
    _ = ∑ i ∈ A, (Q.filter (· ∈ interior (p i))).card := by
      simp_rw [load, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ A, L := sum_le_sum fun i hi =>
      (card_le_card (fun _ hv => (mem_filter.mp hv).2)).trans ((interior_card_le_length (p i)).trans (hL i hi))
    _ = _ := by simp

/-- The sharper bound applied to the completed routing. -/
theorem Solution.saturated_card_sharp [Fintype ι] {S : Finset V} {K : C → Finset V}
    {L Λ B : ℕ} {p : Paths G job} (s : Solution G S K job L Λ B p) (hΛ : 0 < Λ) :
    (saturated S univ p Λ).card ≤ Fintype.card ι * L / Λ :=
  RouteMany.saturated_card_sharp _ _ _ hΛ fun i _ => (s.paths i).short

-- State just the invariants on the chosen indices. Off that set, the paths
-- can be arbitrary: in particular nothing there contributes to the edge or vertex budgets.
private structure Stage (K : C → Finset V) (A : Finset ι) (p : Paths G job) (L Λ : ℕ) : Prop where
  paths : ∀ i ∈ A, PathOK K (job i) L (p i)
  sep : (A : Set ι).Pairwise fun i j => Disjoint (p i).edgeSet (p j).edgeSet ∧
    ((job i).batch = (job j).batch → Disjoint (interior (p i)) (interior (p j)))
  capacity : ∀ v, load A p v ≤ Λ

private theorem Stage.insert_path {K : C → Finset V} {A : Finset ι} {p : Paths G job} {L Λ : ℕ}
    (st : Stage K A p L Λ) {i : ι} (hi : i ∉ A) (q : G.Walk (job i).src (job i).dst)
    (hq : PathOK K (job i) L q) (he : Disjoint q.edgeSet (usedEdges A p : Set (Sym2 V)))
    (hb : Disjoint (interior q) (batchVertices A p (job i).batch))
    (hcap : ∀ v ∈ interior q, load A p v < Λ) [DecidableEq ι] :
    ∃ p' : Paths G job, Stage K (insert i A) p' L Λ := by
  let p' : Paths G job := Function.update p i q
  have fresh : p' i = q := Function.update_self ..
  have old (j : ι) (hj : j ∈ A) : p' j = p j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) q p
  refine ⟨p', ⟨?_, ?_, ?_⟩⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa only [fresh] using hq
    · rw [old j hj]; exact st.paths j hj
  · rw [coe_insert, Set.pairwise_insert_of_notMem (show i ∉ (A : Set ι) from hi)]
    constructor
    · intro a ha b hba hab
      rw [old a ha, old b hba]; exact st.sep ha hba hab
    · intro j hj
      rw [fresh, old j hj]
      have hedge := he.mono_right (show (p j).edgeSet ⊆ (usedEdges A p : Set (Sym2 V)) from
        fun e h => mem_usedEdges.mpr ⟨j, hj, h⟩)
      have hmid (h : (job i).batch = (job j).batch) : Disjoint (interior q) (interior (p j)) :=
        hb.mono_right fun v hv => mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, h.symm⟩,
          List.mem_toFinset.mpr (mem_interior.mp hv).1⟩
      exact ⟨⟨hedge, hmid⟩, ⟨hedge.symm, fun h => (hmid h.symm).symm⟩⟩
  · intro v
    have hf : (A.filter fun j => v ∈ interior (p' j)) = A.filter fun j => v ∈ interior (p j) :=
      filter_congr fun j hj => by rw [old j hj]
    rw [load, filter_insert, hf, fresh]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [hi])]; exact hcap v h
    · exact st.capacity v

/-- `route` with `|jobs| * L / Λ` in place of `|jobs| * (L + 1) / Λ`.
The oracle still avoids *all* used edges, and interiors still avoid the static
ban as well as the earlier supports of their batch. -/
theorem route_sharp [Fintype ι] (G : SimpleGraph V) (S : Finset V) (K : C → Finset V)
    (job : ι → RouteJob V C) {L D0 h Λ B R T : ℕ} (hK : ∀ c, K c ⊆ S)
    (hends : ∀ i, (job i).src ∈ K (job i).region ∧ (job i).dst ∈ K (job i).region)
    (hend : ∀ v, endpointLoad job univ v ≤ B)
    (hbatch : ∀ b, (univ.filter fun i => (job i).batch = b).card ≤ R)
    (hban : ∀ i, (job i).ban.card ≤ T) (hΛ : 0 < Λ) (hD : 2 * Λ + B ≤ D0)
    (hroom : T + Fintype.card ι * L / Λ + R * (L + 1) + 2 * D0 < h)
    (oracle : Oracle G S K L D0 h) : ∃ p : Paths G job, Solution G S K job L Λ B p := by
  classical
  have seed (i : ι) : Nonempty (G.Walk (job i).src (job i).dst) := by
    obtain ⟨q, _⟩ := oracle _ _ (hends i).1 _ (hends i).2 ∅ ⊥ (by simp [degreeOn])
      (by simpa using (Nat.le_add_left (2 * D0) _).trans_lt hroom)
    exact ⟨q⟩
  have build (A : Finset ι) : ∃ p : Paths G job, Stage K A p L Λ := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun i => (seed i).some, ⟨by simp, by simp, by simp [load]⟩⟩
    | insert i A hi ih =>
      obtain ⟨p, st⟩ := ih
      have hlen (a) (ha : a ∈ A) := (st.paths a ha).short
      let Z := (job i).ban ∪ saturated S A p Λ ∪ batchVertices A p (job i).batch
      have hs := (saturated_card_sharp S A p hΛ hlen).trans <|
        Nat.div_le_div_right (Nat.mul_le_mul_right L A.card_le_univ)
      have hb := (batchVertices_card_le A p (job i).batch hlen).trans <| Nat.mul_le_mul_right _
        ((card_le_card (filter_subset_filter _ (subset_univ A))).trans (hbatch (job i).batch))
      have hz : Z.card ≤ T + Fintype.card ι * L / Λ + R * (L + 1) :=
        (card_union_le ..).trans <| Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (hban i) hs)) hb
      have hd (v : V) : degreeOn (fromEdgeSet (usedEdges A p : Set (Sym2 V))) S v ≤ D0 := by
        apply (degreeOn_le_incidence ..).trans
        apply (incidence_usedEdges_le A p (fun a ha => (st.paths a ha).simple) v).trans
        exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (st.capacity v))
          ((endpointLoad_mono (subset_univ A) job v).trans (hend v))).trans hD
      obtain ⟨q, hq, hqL, hqv, hqe⟩ := oracle _ _ (hends i).1 _ (hends i).2 Z _
        (fun v _ => hd v) ((Nat.add_le_add_right hz _).trans_lt hroom)
      rw [edgeSet_from_usedEdges] at hqe
      have region (v) (hv : v ∈ q.support) : v ∈ K (job i).region := by
        by_cases hx : v = (job i).src
        · exact hx ▸ (hends i).1
        by_cases hy : v = (job i).dst
        · exact hy ▸ (hends i).2
        exact (hqv v hv hx hy).1
      have avoid : Disjoint (interior q) Z := disjoint_left.mpr fun {v} hv =>
        let ⟨h, hx, hy⟩ := mem_interior.mp hv; (hqv v h hx hy).2
      obtain ⟨hab, hpast⟩ := disjoint_union_right.mp avoid
      obtain ⟨hstatic, hsat⟩ := disjoint_union_right.mp hab
      apply st.insert_path hi q ⟨hq, hqL, region, hstatic⟩ hqe hpast
      intro v hv
      apply Nat.lt_of_not_le
      exact fun h => disjoint_left.mp hsat hv (mem_filter.mpr ⟨hK _ (region v (mem_interior.mp hv).1), h⟩)
  obtain ⟨p, st⟩ := build univ
  have hp (i : ι) := st.paths i (mem_univ _)
  refine ⟨p, ⟨hp, fun _ _ hij => (st.sep (mem_univ _) (mem_univ _) hij).1,
    fun _ _ hij => (st.sep (mem_univ _) (mem_univ _) hij).2, st.capacity, hend, ?_⟩⟩
  intro e he
  refine ⟨G.not_isDiag_of_mem_edgeSet (usedEdges_subset _ p he), ?_⟩
  obtain ⟨i, _, hi⟩ := mem_usedEdges.mp he
  exact fun v hv => hK _ ((hp i).region v (Walk.mem_support_of_mem_edges hi hv))

end EG.RouteMany
