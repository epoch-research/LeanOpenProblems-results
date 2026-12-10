import Submission.Pack184Channels

/-!
# Bounded maximal channel packings

Maximize the total number of channels across the ordered pairs, subject to
edge separation and the two local caps. The set of attainable *sizes* is
bounded, so this argument needs no finite enumeration of the vertex type.
-/

namespace EG184.Routing.Packing

variable {I V : Type*} [Fintype I]

/-- The constraints preserved by inserting a single available channel. -/
structure Feasible (C : I → Finset V) (E : Finset (Sym2 V)) (M D : ℕ) (B : Batch I V) : Prop where
  valid : ∀ ij p, p ∈ B ij → channel C ij p ∧ footprint p ⊆ E
  separated : ∀ i j p q, p ∈ B i → q ∈ B j → (i, p) ≠ (j, q) →
    Disjoint (footprint p) (footprint q)
  capacity : ∀ ij, (B ij).card ≤ M
  cap : open scoped Classical in ∀ ij x, ((B ij).filter (fun p ↦ x ∈ p)).card ≤ D

variable {C : I → Finset V} {E : Finset (Sym2 V)} {M D : ℕ} {B : Batch I V}

private def total (B : Batch I V) := ∑ ij, (B ij).card

private theorem feasible_empty : Feasible C E M D (fun _ ↦ ∅) := by
  classical
  constructor <;> simp

private theorem Feasible.total_le (h : Feasible C E M D B) : total B ≤ Fintype.card (I × I) * M :=
  calc
    _ ≤ ∑ _ij : I × I, M := Finset.sum_le_sum fun ij _ ↦ h.capacity ij
    _ = _ := by simp

private theorem exists_largest (C : I → Finset V) (E : Finset (Sym2 V)) (M D : ℕ) :
    ∃ B, Feasible C E M D B ∧ ∀ B', Feasible C E M D B' → total B' ≤ total B := by
  classical
  let P (n : ℕ) := ∃ B, Feasible C E M D B ∧ total B = n
  have h0 : P 0 := ⟨fun _ ↦ ∅, feasible_empty, by simp [total]⟩
  obtain ⟨B, hB, hsize⟩ := Nat.findGreatest_spec (n := Fintype.card (I × I) * M) (Nat.zero_le _) h0
  refine ⟨B, hB, fun B' h' ↦ ?_⟩
  rw [hsize]
  exact Nat.le_findGreatest h'.total_le (show P (total B') from ⟨B', h', rfl⟩)

open scoped Classical in
/-- An edge-fresh channel in an unfilled pair increases the total if none of
its vertices has hit the pair's load cap. -/
private theorem Feasible.augment (h : Feasible C E M D B) {ij : I × I} {p : List V}
    (hc : channel C ij p) (he : footprint p ⊆ E) (hf : Disjoint (footprint p) (batchEdges B))
    (hroom : (B ij).card < M) (hload : ∀ x ∈ p, ((B ij).filter (fun q ↦ x ∈ q)).card < D) :
    ∃ B', Feasible C E M D B' ∧ total B < total B' := by
  classical
  have fresh {j : I × I} {q : List V} (hq : q ∈ B j) : Disjoint (footprint p) (footprint q) :=
    hf.mono_right (footprint_subset_batchEdges hq)
  have hnot : p ∉ B ij := by
    obtain ⟨e, hep⟩ := hc.footprint_nonempty
    exact fun hp ↦ Finset.disjoint_left.mp (fresh hp) hep hep
  let B' : Batch I V := fun j ↦ if j = ij then insert p (B j) else B j
  have mem' {j : I × I} {q : List V} : q ∈ B' j ↔ (j = ij ∧ q = p) ∨ q ∈ B j := by
    by_cases hj : j = ij <;> simp [B', hj]
  refine ⟨B', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j q hq
    rcases mem'.mp hq with ⟨rfl, rfl⟩ | hold
    · exact ⟨hc, he⟩
    · exact h.valid _ _ hold
  · intro j k q r hq hr hne
    rcases mem'.mp hq with ⟨rfl, rfl⟩ | hq_old
    · rcases mem'.mp hr with ⟨rfl, rfl⟩ | hr_old
      · exact (hne rfl).elim
      · exact fresh hr_old
    · rcases mem'.mp hr with ⟨rfl, rfl⟩ | hr_old
      · exact (fresh hq_old).symm
      · exact h.separated _ _ _ _ hq_old hr_old hne
  · intro j
    by_cases hj : j = ij
    · simpa [B', hj, Finset.card_insert_of_notMem hnot] using Nat.succ_le_of_lt hroom
    · simpa [B', hj] using h.capacity j
  · intro j x
    by_cases hj : j = ij
    · subst j
      by_cases hx : x ∈ p
      · simpa [B', Finset.filter_insert, hx] using
          (Finset.card_insert_le p ((B ij).filter (fun q ↦ x ∈ q))).trans (Nat.succ_le_of_lt (hload x hx))
      · simpa [B', Finset.filter_insert, hx] using h.cap ij x
    · simpa [B', hj] using h.cap j x
  · apply Finset.sum_lt_sum (fun j _ ↦ Finset.card_le_card (fun _ hq ↦ mem'.mpr (Or.inr hq)))
    exact ⟨ij, Finset.mem_univ _, by simp [B', Finset.card_insert_of_notMem hnot]⟩

open scoped Classical in
/-- Maximal against every single-channel augmentation, simultaneously for
all ordered pairs. -/
theorem exists_maximal_batch (C : I → Finset V) (E : Finset (Sym2 V)) (M D : ℕ) :
    ∃ B, Feasible C E M D B ∧ ∀ ij p, channel C ij p → footprint p ⊆ E →
      Disjoint (footprint p) (batchEdges B) →
      (∀ x ∈ p, ((B ij).filter (fun q ↦ x ∈ q)).card < D) → (B ij).card = M := by
  classical
  obtain ⟨B, h, hmax⟩ := exists_largest C E M D
  refine ⟨B, h, fun ij p hc he hf hl ↦ (h.capacity ij).eq_of_not_lt fun hroom ↦ ?_⟩
  obtain ⟨B', h', hlt⟩ := h.augment hc he hf hroom hl
  exact hlt.not_ge (hmax B' h')

open scoped Classical in
/-- In a single pair each saturated vertex costs `D` incidences, while each
selected channel pays for at most three distinct vertices. -/
theorem Feasible.saturated_card_le (h : Feasible C E M D B) (ij : I × I) (S : Finset V)
    (hs : ∀ x ∈ S, D ≤ ((B ij).filter (fun q ↦ x ∈ q)).card) : S.card * D ≤ 3 * M := by
  classical
  calc
    _ ≤ (B ij).card * 3 := by
      apply Finset.card_mul_le_card_mul (fun (x : V) (p : List V) ↦ x ∈ p) hs
      intro p hp
      have hsub : S.bipartiteBelow (fun (x : V) (q : List V) ↦ x ∈ q) p ⊆ p.toFinset :=
        fun _ hx ↦ List.mem_toFinset.mpr ((Finset.mem_bipartiteBelow _).mp hx).2
      exact (Finset.card_le_card hsub).trans (h.valid ij p hp).1.card_toFinset_le
    _ ≤ M * 3 := Nat.mul_le_mul_right _ (h.capacity ij)
    _ = _ := Nat.mul_comm ..

end EG184.Routing.Packing
