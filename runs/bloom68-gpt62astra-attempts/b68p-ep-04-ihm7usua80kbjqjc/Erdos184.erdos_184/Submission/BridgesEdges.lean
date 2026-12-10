import Submission.Interface

/-! Truncated edge sets, with an incidence budget at every vertex. -/

namespace EG.BridgeConstruction
open Finset
variable {V I : Type*}

open Classical in
/-- Incidence degree in a finset of unordered edges. -/
noncomputable def inc (H : Finset (Sym2 V)) (v : V) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

/-- Double count the incidences between `X` and `H`; an edge has at most two ends. -/
theorem sum_inc_le (H : Finset (Sym2 V)) (X : Finset V) : ∑ v ∈ X, inc H v ≤ 2 * H.card := by
  classical
  let rel (v : V) (e : Sym2 V) := v ∈ e
  calc
    _ = ∑ e ∈ H, (X.bipartiteBelow rel e).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ ∑ _e ∈ H, 2 := by
      apply sum_le_sum
      intro e _
      have hs : X.bipartiteBelow rel e ⊆ e.toFinset := fun v hv =>
        Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
      apply (card_le_card hs).trans
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [mul_comm]

/-- A maximum-size feasible subfamily. If its cardinality constraint is slack,
an omitted edge cannot be inserted because of a saturated endpoint. -/
theorem exists_truncated (E : Finset (Sym2 V)) (L B : ℕ) :
    ∃ H ⊆ E, H.card ≤ B ∧ (∀ v, inc H v ≤ L) ∧
      (H.card < B → ∀ e ∈ E, (∀ v ∈ e, inc H v < L) → e ∈ H) := by
  classical
  let F := E.powerset.filter fun H => H.card ≤ B ∧ ∀ v, inc H v ≤ L
  have memF (H : Finset (Sym2 V)) : H ∈ F ↔ H ⊆ E ∧ H.card ≤ B ∧ ∀ v, inc H v ≤ L := by
    simp only [F, mem_filter, mem_powerset]
  have empty : ∅ ∈ F := (memF _).mpr (by simp [inc])
  obtain ⟨H, hHF, hmax⟩ := exists_max_image F card ⟨_, empty⟩
  obtain ⟨hsub, hB, hL⟩ := (memF _).mp hHF
  refine ⟨H, hsub, hB, hL, ?_⟩
  intro hlt e he hfree
  by_contra hmissing
  have hc := card_insert_of_notMem hmissing
  have hin : insert e H ∈ F := by
    refine (memF _).mpr ⟨insert_subset he hsub, by omega, ?_⟩
    intro v
    unfold inc
    rw [filter_insert]
    by_cases hv : v ∈ e
    · have hne : e ∉ H.filter (fun f => v ∈ f) := fun h => hmissing (mem_filter.mp h).1
      rw [if_pos hv, card_insert_of_notMem hne]
      exact hfree v hv
    · rw [if_neg hv]; exact hL v
  have := hmax _ hin
  omega

open Classical in
/-- All vertices marked in any row (marks can be restricted to the terminals). -/
noncomputable def marks (Q : Finset I) (H : I → Finset (Sym2 V)) (T : Finset V) (L : ℕ) :=
  Q.biUnion fun i => T.filter (fun v => L ≤ inc (H i) v)

theorem card_marks_mul (Q : Finset I) (H : I → Finset (Sym2 V)) (T : Finset V) (L B : ℕ)
    (hB : ∀ i ∈ Q, (H i).card ≤ B) : (marks Q H T L).card * L ≤ Q.card * (2 * B) := by
  classical
  let Z (i : I) := T.filter (fun v => L ≤ inc (H i) v)
  have row (i : I) (hi : i ∈ Q) : (Z i).card * L ≤ 2 * B := calc
    _ = ∑ _v ∈ Z i, L := by simp
    _ ≤ ∑ v ∈ Z i, inc (H i) v := sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ 2 * (H i).card := sum_inc_le _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (hB i hi)
  calc
    _ ≤ (∑ i ∈ Q, (Z i).card) * L := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i ∈ Q, (Z i).card * L := sum_mul ..
    _ ≤ ∑ _i ∈ Q, 2 * B := sum_le_sum row
    _ = _ := by simp

open Classical in
theorem unmarked_lt {Q : Finset I} {H : I → Finset (Sym2 V)} {T : Finset V} {L : ℕ}
    {v : V} (hv : v ∈ T \ marks Q H T L) {i : I} (hi : i ∈ Q) : inc (H i) v < L := by
  by_contra! hsat
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hsat⟩⟩)

open Classical in
/-- Edges meeting `A`. Their number is bounded by the load of `A` in the row. -/
noncomputable def hit (H : Finset (Sym2 V)) (A : Finset V) :=
  A.biUnion fun v => H.filter (fun e => v ∈ e)

theorem mem_hit {H : Finset (Sym2 V)} {A : Finset V} {e : Sym2 V} :
    e ∈ hit H A ↔ e ∈ H ∧ ∃ v ∈ e, v ∈ A := by
  classical
  simp only [hit, mem_biUnion, mem_filter]; grind

theorem card_hit_le (H : Finset (Sym2 V)) (A : Finset V) :
    (hit H A).card ≤ ∑ v ∈ A, inc H v := by
  classical
  exact card_biUnion_le

end EG.BridgeConstruction
