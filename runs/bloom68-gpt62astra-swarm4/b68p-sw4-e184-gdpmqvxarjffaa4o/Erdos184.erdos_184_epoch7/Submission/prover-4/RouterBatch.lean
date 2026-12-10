import Submission.RouterDefs
import Submission.CoreScale

/-!
# Greedy batch routing with a per-vertex endpoint budget

A partial routing pays twice for each request already processed with endpoint
`v`. Non-endpoint uses cost nothing against this budget: such a use is allowed
only while the old load is at most the saturation threshold, and even then a
simple path adds at most two neighbors.
-/

namespace EG.High

open Finset Erdos184.Core

section

variable {I V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private lemma pathNeighbors_empty_of_notMem {a b : V} (p : G.Walk a b) {v : V}
    (hv : v ∉ p.support) : usedNeighbors univ p.edges.toFinset v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact hv (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp (mem_usedNeighbors.mp hw).2))

/-- In the global used-neighbor count, any simple path contributes at most two
neighbors. This also covers nil walks and vertices outside the support. -/
private lemma pathNeighbors_card_le_two {a b : V} {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    (usedNeighbors univ p.edges.toFinset v).card ≤ 2 := by
  by_cases hn : p.Nil
  · cases hn
    simp [usedNeighbors]
  by_cases hv : v ∈ p.support
  swap
  · simp [pathNeighbors_empty_of_notMem p hv]
  have hset : (usedNeighbors univ p.edges.toFinset v : Set V) = p.toSubgraph.neighborSet v := by
    ext w
    simp [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
  rw [← Set.ncard_coe_finset, hset]
  by_cases hva : v = a
  · simp [hva, hp.neighborSet_toSubgraph_startpoint hn]
  by_cases hvb : v = b
  · simp [hvb, hp.neighborSet_toSubgraph_endpoint hn]
  obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
  have h0 : i ≠ 0 := fun he ↦ hva (by simpa [he] using hi.symm)
  have hlt : i < p.length := lt_of_le_of_ne hle (fun he ↦ hvb (by simpa [he] using hi.symm))
  rw [← hi, hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 hlt]

omit [Fintype V] [DecidableEq V] in
private lemma mem_interior_of_nonendpoint {a b v : V} {p : G.Walk a b} (hv : v ∈ p.support)
    (ha : v ≠ a) (hb : v ≠ b) : v ∈ p.support.tail.dropLast := by
  cases p with
  | nil => exact False.elim (ha (by simpa using hv))
  | cons h q =>
    have ht : v ∈ q.support := (List.mem_cons.mp hv).resolve_left ha
    rw [← q.dropLast_support_concat] at ht
    exact (List.mem_append.mp ht).resolve_right (by simpa using hb)

private lemma usedNeighbors_union (A B : Finset (Sym2 V)) (v : V) :
    usedNeighbors univ (A ∪ B) v = usedNeighbors univ A v ∪ usedNeighbors univ B v := by
  ext w
  simp

private noncomputable abbrev load (A : Finset (Sym2 V)) (v : V) : ℕ :=
  (usedNeighbors univ A v).card

/-- Count requests, not endpoint slots: a job with two equal endpoints need
only be paid for once. -/
private def paid (x y : I → V) (D : Finset I) (v : V) : ℕ :=
  (D.filter fun j ↦ x j = v ∨ y j = v).card

private lemma addPath_load {r : ℕ} {x y : I → V} [DecidableEq I] {D : Finset I}
    {j : I} (hj : j ∉ D) {U B : Finset (Sym2 V)} {q : G.Walk (x j) (y j)} (hq : q.IsPath)
    (hsat : ∀ v ∈ q.support.tail.dropLast, load B v ≤ r^700)
    (hprev : ∀ v, load B v ≤ max (load U v) (r^700 + 2) + 2 * paid x y D v) (v : V) :
    load (B ∪ q.edges.toFinset) v ≤ max (load U v) (r^700 + 2) + 2 * paid x y (insert j D) v := by
  have hinc : load (B ∪ q.edges.toFinset) v ≤ load B v + 2 := by
    unfold load
    rw [usedNeighbors_union]
    exact (card_union_le ..).trans (Nat.add_le_add_left (pathNeighbors_card_le_two hq v) _)
  by_cases hEnd : x j = v ∨ y j = v
  · have hpaid : paid x y (insert j D) v = paid x y D v + 1 := by
      simp [paid, filter_insert, hEnd, hj]
    rw [hpaid, Nat.mul_succ, ← Nat.add_assoc]
    exact hinc.trans (Nat.add_le_add_right (hprev v) 2)
  have hpaid : paid x y (insert j D) v = paid x y D v := by simp [paid, filter_insert, hEnd]
  rw [hpaid]
  by_cases hv : v ∈ q.support
  · have hvi := mem_interior_of_nonendpoint hv (fun he ↦ hEnd (.inl he.symm))
        (fun he ↦ hEnd (.inr he.symm))
    calc
      _ ≤ load B v + 2 := hinc
      _ ≤ r^700 + 2 := Nat.add_le_add_right (hsat v hvi) 2
      _ ≤ max (load U v) (r^700 + 2) := le_max_right ..
      _ ≤ _ := Nat.le_add_right ..
  · simpa only [load, usedNeighbors_union, pathNeighbors_empty_of_notMem q hv, union_empty]
      using hprev v

private lemma card_budget {r t a m : ℕ} (hr : 64 ≤ r) (ha : a ≤ t * r^1084) (hm : m ≤ r^1038) :
    a + 3 * r^44 * m ≤ (t+1) * r^1084 := by
  have h : 3 * r^44 * r^1038 ≤ r^1084 := by
    rw [Nat.mul_assoc, ← pow_add]
    exact const_mul_pow_le_pow (by omega) (by decide) (by omega)
  rw [Nat.add_mul t 1, Nat.one_mul]
  exact Nat.add_le_add ha ((Nat.mul_le_mul_left _ hm).trans h)

set_option exponentiation.threshold 1100 in
private lemma load_budget {r t d n : ℕ} (hr : 64 ≤ r) (hd : d ≤ t * r^710) (hn : n ≤ r^680) :
    max d (r^700 + 2) + 2 * n ≤ (t+1) * r^710 := by
  have hsmall : r^680 ≤ r^700 := Nat.pow_le_pow_right (n := r) ((by decide : 1 ≤ 64).trans hr) (by decide : 680 ≤ 700)
  have hone : 1 ≤ r^700 := Nat.one_le_pow 700 r (by omega)
  have hbig : 5 * r^700 ≤ r^710 := const_mul_pow_le_pow (by omega) (by decide) (by omega)
  rw [Nat.add_mul t 1, Nat.one_mul]
  rcases le_total d (r^700 + 2) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

variable {x y : I → V}

/-- All and only the initial reservations and the edges of completed jobs. -/
private def booked (U : Finset (Sym2 V)) (D : Finset I) (p : (j : I) → G.Walk (x j) (y j)) :
    Finset (Sym2 V) := U ∪ D.biUnion fun j ↦ (p j).edges.toFinset

private structure GoodRoute {a b : V} (r : ℕ) (S T : Finset V) (U : Finset (Sym2 V))
    (p : G.Walk a b) : Prop where
  isPath : p.IsPath
  length_le : p.length ≤ 3 * r^44
  interior : ∀ v ∈ p.support.tail.dropLast, v ∈ S \ T
  avoid : Disjoint p.edges.toFinset (insert s(a, b) U)

private structure PartialBatch (r : ℕ) (R W : I → Finset V) (U : Finset (Sym2 V))
    (D : Finset I) (p : (j : I) → G.Walk (x j) (y j)) : Prop where
  good : ∀ i ∈ D, GoodRoute r (R i) (W i) U (p i)
  separate : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset
  card_le : (booked U D p).card ≤ U.card + 3 * r^44 * D.card
  load_le : ∀ v : V, load (booked U D p) v ≤ max (load U v) (r^700 + 2) + 2 * paid x y D v

variable {r t : ℕ} {R W : I → Finset V} {U : Finset (Sym2 V)}

/-- The more precise paid bounds imply the coarse post-batch budget even
before the full set of requests has been processed. -/
private lemma partial_state [Fintype I] {D : Finset I} {p : (j : I) → G.Walk (x j) (y j)}
    (hp : PartialBatch r R W U D p) (hr : 64 ≤ r) (hU : RouterState r t U)
    (hI : Fintype.card I ≤ r^1038)
    (hEnd : ∀ v : V, ((univ : Finset I).filter fun j ↦ x j = v ∨ y j = v).card ≤ r^680) :
    RouterState r (t+1) (booked U D p) := by
  refine ⟨hp.card_le.trans (card_budget hr hU.card_le (D.card_le_univ.trans hI)), fun v ↦ ?_⟩
  have hn : paid x y D v ≤ r^680 := (card_le_card (filter_subset_filter _ (subset_univ D))).trans
    (hEnd v)
  exact (hp.load_le v).trans (load_budget hr (hU.load_le v) hn)

/-- Insert a single witness into a partial routing. Only the entry for the
fresh request is changed; its disjointness from the whole booking implies
its disjointness from each previously processed request. -/
private lemma partial_insert [DecidableEq I] {D : Finset I} {j : I} (hj : j ∉ D)
    {p : (i : I) → G.Walk (x i) (y i)} (hp : PartialBatch r R W U D p)
    {q : G.Walk (x j) (y j)} (hq : q.IsPath) (hlen : q.length ≤ 3 * r^44)
    (havoid : Disjoint q.edges.toFinset (insert s(x j, y j) (booked U D p)))
    (hint : ∀ v ∈ q.support.tail.dropLast, v ∈ R j \ W j ∧ load (booked U D p) v ≤ r^700) :
    ∃ p' : (i : I) → G.Walk (x i) (y i), PartialBatch r R W U (insert j D) p' := by
  let p' := Function.update p j q
  have hnew : p' j = q := Function.update_self ..
  have hold (i : I) (hi : i ∈ D) : p' i = p i :=
    Function.update_of_ne (fun (he : i = j) ↦ hj (he ▸ hi)) q p
  have hprev : (D.biUnion fun i ↦ (p' i).edges.toFinset) = D.biUnion fun i ↦ (p i).edges.toFinset :=
    biUnion_congr rfl fun i hi ↦ by rw [hold i hi]
  have hbook : booked U (insert j D) p' = booked U D p ∪ q.edges.toFinset := by
    simp only [booked, biUnion_insert, hnew, hprev]
    ac_rfl
  have hfresh (i : I) (hi : i ∈ D) : Disjoint q.edges.toFinset (p i).edges.toFinset :=
    disjoint_of_subset_right ((subset_biUnion_of_mem (fun k ↦ (p k).edges.toFinset) hi).trans
      subset_union_right) (disjoint_insert_right.mp havoid).2
  refine ⟨p', ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    rcases mem_insert.mp hi with he | hi
    · subst i
      rw [hnew]
      exact ⟨hq, hlen, fun v hv ↦ (hint v hv).1,
        disjoint_of_subset_right (insert_subset_insert _ subset_union_left) havoid⟩
    · rw [hold i hi]
      exact hp.good i hi
  · intro a ha b hb hab
    rcases mem_insert.mp ha with he | ha
    · subst a
      have hbD := (mem_insert.mp hb).resolve_left hab.symm
      rw [hnew, hold b hbD]
      exact hfresh b hbD
    · rcases mem_insert.mp hb with he | hb
      · subst b
        rw [hold a ha, hnew]
        exact (hfresh a ha).symm
      · rw [hold a ha, hold b hb]
        exact hp.separate a ha b hb hab
  · rw [hbook, card_insert_of_notMem hj, Nat.mul_succ, ← Nat.add_assoc]
    have he : q.edges.toFinset.card ≤ 3 * r^44 :=
      q.edges.toFinset_card_le.trans (by simpa only [q.length_edges] using hlen)
    exact (card_union_le ..).trans (Nat.add_le_add hp.card_le he)
  · intro v
    rw [hbook]
    exact addPath_load hj hq (fun w hw ↦ (hint w hw).2) hp.load_le v

end

/-- Greedily route a finite batch. The single-step oracle sees every old edge
but no edge from an unprocessed job. Each completed job pays for at most two
new neighbors of its endpoints. -/
theorem routeBatch_of_available {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r t : ℕ} {x y : I → V} {R W : I → Finset V} {U : Finset (Sym2 V)}
    (s : StepAvailable G r x y R W) (hr : 64 ≤ r) (ht : t ≤ 10) (hU : RouterState r t U) (hI : Fintype.card I ≤ r^1038)
    (hEnd : ∀ v : V, ((univ : Finset I).filter fun j ↦ x j = v ∨ y j = v).card ≤ r^680) :
    ∃ p : (j : I) → G.Walk (x j) (y j), BatchRoutes r t R W U p := by
  classical
  have build (D : Finset I) : ∃ p : (j : I) → G.Walk (x j) (y j), PartialBatch r R W U D p := by
    induction D using Finset.induction_on with
    | empty =>
      -- The unused entries are mere inhabitants, never part of `booked`.
      let p (j : I) := (s j ∅ (by simp) (by simp [usedNeighbors]) (by simp [usedNeighbors])).choose
      refine ⟨p, ⟨by simp, by simp, by simp [booked], ?_⟩⟩
      intro v
      simp [booked, paid]
    | @insert j D hj ih =>
      obtain ⟨p, hp⟩ := ih
      have hB := partial_state hp hr hU hI hEnd
      have hc : (booked U D p).card ≤ r^1090 := hB.card_le.trans
        (const_mul_pow_le_pow (by omega) (by decide) (by omega))
      have hd (v : V) : load (booked U D p) v ≤ r^800 := (hB.load_le v).trans
        (const_mul_pow_le_pow (by omega) (by decide) (by omega))
      obtain ⟨q, hq, hlen, havoid, hint⟩ := s j _ hc (hd _) (hd _)
      exact partial_insert hj hp hq hlen havoid hint
  obtain ⟨p, hp⟩ := build univ
  exact ⟨p, {
    isPath := fun j ↦ (hp.good j (mem_univ j)).isPath
    length_le := fun j ↦ (hp.good j (mem_univ j)).length_le
    interior := fun j ↦ (hp.good j (mem_univ j)).interior
    avoid := fun j ↦ (hp.good j (mem_univ j)).avoid
    pairwise_disjoint := fun i j ↦ hp.separate i (mem_univ i) j (mem_univ j)
    state := partial_state hp hr hU hI hEnd }⟩

end EG.High
