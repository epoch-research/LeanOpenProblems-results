import Submission.SparsePacket
import Submission.SparseBudget

/-!
# The sparse step of the cycle-partition induction

Peeling circuits of length strictly larger than the threshold produces an exactly accounted
family and a residual edge set of bounded circumference. DFS packets in this residual have
summable vertex overhead, while the original edge count bounds the number of peeled circuits.
-/

namespace EG

variable {V : Type*}

/-- Peel long circuits, leaving a graph with no such circuit. The set `R` and the already
paid circuits `C` are given in the same ambient vertex type; equality is with multiplicity. -/
theorem peel_long_circuits (E : Finset (Sym2 V)) (t : ℕ) :
    ∃ (R : Finset (Sym2 V)) (C : List (List V)), R ⊆ E ∧
      (∀ p ∈ C, CycleSeq p) ∧
      (↑(C.flatMap links) : Multiset (Sym2 V)) + R.val = E.val ∧
      C.length * t + R.card ≤ E.card ∧
      ∀ p : List V, CycleSeq p → (↑(links p) : Multiset _) ≤ R.val → (links p).length ≤ t := by
  classical
  by_cases hc : ∀ p : List V, CycleSeq p → (↑(links p) : Multiset _) ≤ E.val → (links p).length ≤ t
  · exact ⟨E, [], Finset.Subset.refl _, by simp, by simp, by simp, hc⟩
  push Not at hc
  obtain ⟨p, hp, he, hl⟩ := hc
  let E' : Finset (Sym2 V) := ⟨E.val - ↑(links p), Multiset.nodup_of_le tsub_le_self E.nodup⟩
  have hsub : E' ⊆ E := fun _ h ↦ Multiset.mem_of_le (Multiset.sub_le_self _ _) h
  have hmass : (↑(links p) : Multiset _) + E'.val = E.val := add_tsub_cancel_of_le he
  have hsize : (links p).length + E'.card = E.card := by
    simpa only [Multiset.card_add, Multiset.coe_card, Finset.card] using congrArg Multiset.card hmass
  obtain ⟨R, C, hR, hC, hsum, hcount, hstop⟩ := peel_long_circuits E' t
  refine ⟨R, p :: C, hR.trans hsub, fun l hl ↦ (List.mem_cons.mp hl).elim (fun h ↦ h ▸ hp) (hC l), ?_, ?_, hstop⟩
  · simpa only [List.flatMap_cons, ← Multiset.coe_add, add_assoc, hsum] using hmass
  · simp only [List.length_cons, Nat.succ_mul]; omega
termination_by E.card
decreasing_by change E'.card < E.card; omega

/-- A large sparse node only uses the induction hypotheses on smaller packets in the same
vertex type. No density hypothesis on the children, or a-priori vertex `Fintype`, is needed. -/
theorem sparse_branch {S : Finset V} {E : Finset (Sym2 V)} {k t : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (params : SparseBudgetParams S.card k t)
    (hOn : On S E) (hd : (E.card : ℝ) ≤ (S.card : ℝ)^2 / (Real.log S.card)^16)
    (ih : ∀ (T : Finset V) (F : Finset (Sym2 V)), T.card < S.card → On T F → Part F.val (phiBudget C T.card)) :
    Part E.val (phiBudget C S.card) := by
  obtain ⟨R, A, hR, hA, hsum, hcount, hstop⟩ := peel_long_circuits E t
  have hOnR : On S R := fun e he ↦ hOn e (hR he)
  obtain ⟨P, hP⟩ := exists_sparsePackets_of_submultiset hOnR params.k_pos params.t_pos hstop
  let b : Packet V → ℕ := fun q ↦ phiBudget C q.1.card
  obtain ⟨D, hD, he, hl⟩ := hP.glue b (fun q hq ↦
    ih q.1 q.2 ((hP.order q hq).trans_lt params.smaller) (hP.on q hq))
  refine ⟨A ++ D, fun l h ↦ (List.mem_append.mp h).elim (fun hm ↦ Or.inr (hA l hm)) (hD l), ?_, ?_⟩
  · simpa only [List.flatMap_append, ← Multiset.coe_add, he] using hsum
  · let L := P.map (fun q ↦ q.1.card)
    have ho : ∀ i ∈ L, i ≤ k + t := fun i hi ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
      exact hP.order q hq
    have hc := params.budget_nat hC L ho hP.total_order hd (by omega : A.length * t ≤ E.card)
    have hb : L.map (phiBudget C) = P.map b := by simp [L, b, Function.comp_def]
    rw [hb] at hc
    rw [List.length_append]; omega

end EG
