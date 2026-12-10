import Submission.CFSAvChunk

/-! # Paying for long cycles by the edges they remove -/

namespace EG.CFS.Avg

variable {V : Type*} [DecidableEq V]

private theorem vertex_on_path {l : List V} {e : Sym2 V} {z : V}
    (he : e ∈ pathEdges l) (hz : z ∈ e) : z ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp [pathEdges] at he
  | singleton => simp [pathEdges] at he
  | cons_cons a b t _ ih =>
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hz with rfl|rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih b he)

private theorem card_pathEdges (a : V) (l : List V) (hn : (a :: l).Nodup) :
    (pathEdges (a :: l)).card = l.length := by
  induction l generalizing a with
  | nil => simp [pathEdges]
  | cons b l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have he : s(a,b) ∉ pathEdges (b :: l) :=
      fun h ↦ ha (vertex_on_path h (Sym2.mem_mk_left a b))
    rw [pathEdges, Finset.card_insert_of_notMem he, ih b ht, List.length_cons]

private theorem pathEdges_append_subset (p s : List V) : pathEdges p ⊆ pathEdges (p ++ s) := by
  induction p using List.twoStepInduction with
  | nil => simp [pathEdges]
  | singleton => simp [pathEdges]
  | cons_cons a b p _ ih => exact Finset.insert_subset_insert _ (ih b)

/-- A long cycle contains at least `L` distinct edges already before its closing edge. -/
private theorem long_card {l : List V} {L : ℕ} (hn : l.Nodup) (hl : L < l.length) :
    L ≤ (cycEdges l).card := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    calc
      L ≤ t.length := Nat.le_of_lt_succ hl
      _ = (pathEdges (a :: t)).card := (card_pathEdges a t hn).symm
      _ ≤ _ := Finset.card_le_card (pathEdges_append_subset _ _)

/-- Repeatedly remove a simple cycle longer than `L`. Its cost is at most one,
while at least `L` edges disappear. The result is a subgraph of circumference at most `L`. -/
theorem peel (E : Finset (Sym2 V)) (L : ℕ) (hL : 0 < L) :
    ∃ H ⊆ E, cost (E \ H) * L ≤ E.card ∧ ShortCycles H L := by
  classical
  induction E using Finset.strongInduction with | H E ih =>
  by_cases hcirc : ShortCycles E L
  · refine ⟨E, Finset.Subset.rfl, ?_, hcirc⟩
    have hzero : cost (∅ : Finset (Sym2 V)) = 0 := Nat.eq_zero_of_le_zero (cost_le_card _)
    simp [hzero]
  simp only [ShortCycles, not_forall, not_le] at hcirc
  obtain ⟨l, hn, h3, hsub, hlen⟩ := hcirc
  let A := cycEdges l
  let B := E \ A
  have hA : L ≤ A.card := long_card hn hlen
  have hne : A.Nonempty := Finset.card_pos.mp (hL.trans_le hA)
  have hBE : B ⊆ E := Finset.sdiff_subset
  obtain ⟨H, hHB, hpay, hH⟩ := ih B (Finset.sdiff_ssubset hsub hne)
  have hd : Disjoint A (B \ H) := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hu : A ∪ (B \ H) = E \ H := by
    have heq := Finset.sdiff_union_sdiff_cancel hBE hHB
    rw [show E \ B = A from Finset.sdiff_sdiff_eq_self hsub] at heq
    exact heq
  have hone : cost A ≤ 1 := cost_le_one_of_good (Or.inr ⟨l, hn, h3, rfl⟩)
  refine ⟨H, hHB.trans hBE, ?_, hH⟩
  calc
    cost (E \ H) * L = cost (A ∪ (B \ H)) * L := by rw [hu]
    _ ≤ (1 + cost (B \ H)) * L :=
      Nat.mul_le_mul_right _ ((cost_union_le hd).trans (Nat.add_le_add_right hone _))
    _ = L + cost (B \ H) * L := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ A.card + B.card := Nat.add_le_add hA hpay
    _ = E.card := (Nat.add_comm ..).trans (Finset.card_sdiff_add_card_eq_card hsub)

end EG.CFS.Avg
