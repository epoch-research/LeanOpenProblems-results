import Submission.BatchDefs

/-! # Capacity subdivision of demand batches

Subdivision preserves the flattened list literally, including its order and multiplicities.
Its outputs are nonempty contiguous slices of individual input batches. In particular, there
is no regrouping by label, and no assumption on a label type in the subdivision itself.

* `split_batches D b hb` gives the generic subdivision, count bound, and infix witnesses.
* `split_demand_batches lab D b hb hd hm` carries disjointness and monochromatic domains along;
  `MonoDomain.labelCycle` yields the cyclic port condition.
* `verts_le_of_cover_inside'` recovers vertex support from edge support.
* `exists_full_cover oracle B L hL hinside` extends `L` to cover all `B`-incident edges.
-/

namespace EG184

section Subdivision

variable {α : Type*}

/-- Cut one batch at multiples of `b`, omitting the empty final slice if there is one. -/
private def splitOne (b : ℕ) (P : List α) : List (List α) :=
  ((List.replicate (P.length / b + 1) b).splitLengths P).filter fun Z => !Z.isEmpty

private theorem splitOne_spec (b : ℕ) (hb : 0 < b) (P : List α) :
    (splitOne b P).flatten = P ∧ (splitOne b P).length ≤ P.length / b + 1 ∧
      ∀ Z ∈ splitOne b P, Z.IsInfix P ∧ Z ≠ [] ∧ Z.length ≤ b := by
  let sizes := List.replicate (P.length / b + 1) b
  have hsum : P.length ≤ sizes.sum := by
    simpa only [sizes, List.sum_replicate_nat] using
      (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (P.length / b)) hb).le
  have hflat := List.flatten_splitLengths P sizes hsum
  refine ⟨List.flatten_filter_not_isEmpty.trans hflat, ?_, ?_⟩
  · calc (splitOne b P).length ≤ (sizes.splitLengths P).length := List.length_filter_le ..
         _ = P.length / b + 1 := by simp [sizes]
  · intro Z hZ
    obtain ⟨hraw, hne⟩ := List.mem_filter.mp hZ
    refine ⟨hflat ▸ List.infix_of_mem_flatten hraw, by simpa using hne, ?_⟩
    exact List.length_mem_splitLengths P sizes b (fun _ hn => (List.eq_of_mem_replicate hn).le) Z hraw

/-- Deterministic subdivision into nonempty slices of capacity `b` (for `0 < b`). -/
def splitBatches (D : List (List α)) (b : ℕ) : List (List α) := D.flatMap (splitOne b)

theorem splitBatches_spec (D : List (List α)) (b : ℕ) (hb : 0 < b) :
    (splitBatches D b).flatten = D.flatten ∧
      (splitBatches D b).length ≤ D.length + D.flatten.length / b ∧
      ∀ Z ∈ splitBatches D b, (∃ P ∈ D, Z.IsInfix P) ∧ Z ≠ [] ∧ Z.length ≤ b := by
  induction D with
  | nil => simp [splitBatches]
  | cons P D ih =>
    obtain ⟨hf, hn, hm⟩ := splitOne_spec b hb P
    obtain ⟨hfD, hnD, hmD⟩ := ih
    rw [show splitBatches (P :: D) b = splitOne b P ++ splitBatches D b from rfl]
    refine ⟨by rw [List.flatten_append, hf, hfD, List.flatten_cons], ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.flatten_cons]
      have := Nat.div_add_div_le_add_div (x := P.length) (y := D.flatten.length) (z := b)
      omega
    · intro Z hZ
      rcases List.mem_append.mp hZ with hz | hz
      · obtain ⟨hi, he, hc⟩ := hm Z hz
        exact ⟨⟨P, .head _, hi⟩, he, hc⟩
      · obtain ⟨⟨Q, hQ, hi⟩, he, hc⟩ := hmD Z hz
        exact ⟨⟨Q, .tail _ hQ, hi⟩, he, hc⟩

/-- Exact capacity subdivision. The count charges one batch per old batch and at most one
additional batch per `b` items globally. `hin.sublist` converts an origin witness to a sublist. -/
theorem split_batches (D : List (List α)) (b : ℕ) (hb : 0 < b) :
    ∃ E : List (List α), E.flatten = D.flatten ∧ E.length ≤ D.length + D.flatten.length / b ∧
      ∀ Z ∈ E, (∃ P ∈ D, Z.IsInfix P) ∧ Z ≠ [] ∧ Z.length ≤ b :=
  ⟨_, splitBatches_spec D b hb⟩

/-- The same count budget without division. -/
theorem splitBatches_length_mul_le (D : List (List α)) (b : ℕ) (hb : 0 < b) :
    (splitBatches D b).length * b ≤ D.length * b + D.flatten.length := by
  calc (splitBatches D b).length * b ≤ (D.length + D.flatten.length / b) * b :=
         Nat.mul_le_mul_right b (splitBatches_spec D b hb).2.1
       _ = D.length * b + D.flatten.length / b * b := Nat.add_mul ..
       _ ≤ D.length * b + D.flatten.length := Nat.add_le_add_left (Nat.div_mul_le_self ..) _

end Subdivision

open SimpleGraph

variable {V J : Type*} {G : SimpleGraph V}

/-- Subdivision preserves disjointness at the level of occurrences, even for repeated lists. -/
theorem DisjointBatch.sublist {P Q : List (Demand G)} (h : DisjointBatch P) (hs : Q.Sublist P) :
    DisjointBatch Q := List.Pairwise.sublist hs h

/-- A smaller domain of demands can use the same label witness. -/
theorem MonoDomain.subset {lab : V → J} {P Q : List (Demand G)} (h : MonoDomain lab P)
    (hs : Q ⊆ P) : MonoDomain lab Q := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun p hp => hj p (hs hp)⟩

theorem MonoDomain.sublist {lab : V → J} {P Q : List (Demand G)} (h : MonoDomain lab P)
    (hs : Q.Sublist P) : MonoDomain lab Q := h.subset hs.subset

/-- Every subdivision of a *monochromatic domain* remains label-compatible, even though
subdivision need not preserve label compatibility for non-monochromatic batches. -/
theorem MonoDomain.labelCycle {lab : V → J} {P : List (Demand G)} (h : MonoDomain lab P) :
    LabelCycle lab P := by
  obtain ⟨j, hj⟩ := h
  apply labelCycle_of_forall (j := j)
  intro p hp
  exact ⟨hj p hp _ (p.mem_verts.mpr p.walk.start_mem_support),
    hj p hp _ (p.mem_verts.mpr p.walk.end_mem_support)⟩

/-- Capacity subdivision with the inherited batch properties in a form ready for demand prep. -/
theorem split_demand_batches (lab : V → J) (D : List (List (Demand G))) (b : ℕ) (hb : 0 < b)
    (hd : ∀ P ∈ D, DisjointBatch P) (hm : ∀ P ∈ D, MonoDomain lab P) :
    ∃ E : List (List (Demand G)), E.flatten = D.flatten ∧ E.length ≤ D.length + D.flatten.length / b ∧
      (∀ Z ∈ E, DisjointBatch Z) ∧ (∀ Z ∈ E, MonoDomain lab Z) ∧
      (∀ Z ∈ E, Z.length ≤ b) ∧ (∀ Z ∈ E, Z ≠ []) := by
  obtain ⟨E, hf, hn, hs⟩ := split_batches D b hb
  refine ⟨E, hf, hn, ?_, ?_, fun Z hZ => (hs Z hZ).2.2, fun Z hZ => (hs Z hZ).2.1⟩
  · intro Z hZ
    obtain ⟨P, hP, hi⟩ := (hs Z hZ).1
    exact (hd P hP).sublist hi.sublist
  · intro Z hZ
    obtain ⟨P, hP, hi⟩ := (hs Z hZ).1
    exact (hm P hP).sublist hi.sublist

/-- A demand has no isolated support vertices: if its batch covers edges only inside `T`, its
whole vertex set, not just its two ports, lies in `T`. No packing hypothesis is needed. -/
theorem verts_le_of_cover_inside' {P : List (Demand G)} {T : Finset V}
    (h : ∀ u v, s(u,v) ∈ demandCover P → u ∈ T ∧ v ∈ T) {p : Demand G} (hp : p ∈ P) :
    p.verts ⊆ T := by
  intro v hv
  obtain ⟨e, he, hv⟩ := p.mem_verts_iff.mp hv
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb⟩ := h a b (mem_demandCover.mpr ⟨p, hp, he⟩)
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

/-- A batch whose edge cover is supported on a single label fiber is monochromatic there. -/
theorem MonoDomain.of_cover_inside {lab : V → J} {P : List (Demand G)} {T : Finset V} {j : J}
    (h : ∀ u v, s(u,v) ∈ demandCover P → u ∈ T ∧ v ∈ T) (ht : ∀ v ∈ T, lab v = j) :
    MonoDomain lab P :=
  ⟨j, fun _ hp v hv => ht v (verts_le_of_cover_inside' h hp hv)⟩

/-- Pack exactly the `B`-incident edges missing from `S`. Since `S` already contains all
internal edges of `B`, this is a single bipartite instance, disjoint from `S`. -/
theorem pack_incident_residual [Fintype V] (oracle : BipOracle G) (B : Finset V)
    (S : Finset (Sym2 V)) (hinside : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → s(u,v) ∈ S) :
    ∃ N : List (Piece G), IsPack N ∧ Disjoint S (covered N) ∧
      (∀ u v, s(u,v) ∈ covered N ↔ G.Adj u v ∧ (u ∈ B ∨ v ∈ B) ∧ s(u,v) ∉ S) ∧
      N.length ≤ 2 * Fintype.card V := by
  classical
  let C := (G.edgeFinset.filter fun e => ∃ x ∈ e, x ∈ B) \ S
  have hc (u v : V) : s(u,v) ∈ C ↔ G.Adj u v ∧ (u ∈ B ∨ v ∈ B) ∧ s(u,v) ∉ S := by
    simp [C, Sym2.mem_iff, or_and_right, exists_or, and_assoc]
  have hcut (u v : V) (he : s(u,v) ∈ C) : decide (u ∈ B) ≠ decide (v ∈ B) := by
    obtain ⟨ha, hinc, hn⟩ := (hc u v).mp he
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · exact (hn (hinside u hu v hv ha)).elim
    · simp [hu, hv]
    · simp [hu, hv]
    · exact (hinc.elim hu hv).elim
  obtain ⟨N, hN, hcov, hn⟩ := oracle C Finset.univ (fun v => decide (v ∈ B))
    (fun u v he => ((hc u v).mp he).1) (fun _ _ _ => by simp) hcut
  refine ⟨N, hN, ?_, ?_, by simpa only [Finset.card_univ] using hn⟩
  · rw [hcov]
    exact Finset.disjoint_sdiff
  · simpa only [hcov] using hc

/-- Extend an existing pack to cover all edges incident to `B`, at cost at most `2|V|`.
The original pieces are kept; only the exact, disjoint residual above is appended. -/
theorem exists_full_cover [Fintype V] (oracle : BipOracle G) (B : Finset V) (L : List (Piece G))
    (hL : IsPack L) (hinside : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → s(u,v) ∈ covered L) :
    ∃ M : List (Piece G), IsPack M ∧ covered L ⊆ covered M ∧
      (∀ u ∈ B, ∀ v, G.Adj u v → s(u,v) ∈ covered M) ∧ M.length ≤ L.length + 2 * Fintype.card V := by
  classical
  obtain ⟨N, hN, hsep, hnew, hn⟩ := pack_incident_residual oracle B (covered L) hinside
  refine ⟨L ++ N, isPack_append.mpr ⟨hL, hN, hsep⟩, ?_, ?_, ?_⟩
  · rw [covered_append]
    exact Finset.subset_union_left
  · intro u hu v ha
    rw [covered_append, Finset.mem_union]
    by_cases he : s(u,v) ∈ covered L
    · exact .inl he
    · exact .inr ((hnew u v).mpr ⟨ha, .inl hu, he⟩)
  · rw [List.length_append]
    exact Nat.add_le_add_left hn _

end EG184
