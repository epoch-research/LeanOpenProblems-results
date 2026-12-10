import Submission.LongCycle
import Submission.EdgeDecomposition
import Submission.EvenCycles

/-!
# The classical logarithmic cycle-and-edge decomposition bound

Every finite simple graph on `n` vertices has an exact edge decomposition into
connected 2-regular subgraphs and single-edge subgraphs with at most
`(2 * Nat.log 2 n + 3) * n` pieces.

The proof uses only natural-number arithmetic. At dyadic level `j` it bounds the
number of pieces by `2 * n * j + |E| / 2 ^ j + n`. Above the density threshold
`n * 2 ^ (j + 1)`, removing a long cycle pays for one piece by decreasing the
integer-division potential. Below the threshold, the preceding level applies.

This is supporting infrastructure for the classical `O(n log n)` bound, **not**
the original `O(n)` conjecture. It neither imports nor modifies `Submission.Spec`.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V]

private lemma div_pow_le_two_mul {m n j : ℕ} (h : m ≤ n * 2 ^ (j + 1)) :
    m / 2 ^ j ≤ 2 * n := by
  calc
    m / 2 ^ j ≤ ((2 * n) * 2 ^ j) / 2 ^ j :=
      Nat.div_le_div_right (by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h)
    _ = 2 * n := Nat.mul_div_cancel _ (pow_pos (by decide) _)

open scoped Classical in
/-- A dyadic potential bound for an exact cycle-and-single-edge decomposition.
There is no restriction on the number of edges or on the dyadic level `j`. -/
theorem exists_cycle_edge_decomposition_card_le_potential (G : SimpleGraph V) (j : ℕ) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D,
        (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧
      D.card ≤ 2 * Fintype.card V * j + G.edgeFinset.card / 2 ^ j + Fintype.card V := by
  classical
  induction j generalizing G with
  | zero =>
    obtain ⟨D, hDpiece, hDdec, hDcard⟩ := G.exists_single_edge_decomposition
    refine ⟨D, fun H hH => Or.inr (hDpiece H hH), hDdec, ?_⟩
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.zero_add]
    omega
  | succ j outer =>
    generalize hcard : G.edgeFinset.card = m
    induction m using Nat.strong_induction_on generalizing G with
    | h m inner =>
      by_cases hlow : m ≤ Fintype.card V * 2 ^ (j + 1)
      · obtain ⟨D, hDpiece, hDdec, hDcard⟩ := outer G
        refine ⟨D, hDpiece, hDdec, ?_⟩
        have hdiv := div_pow_le_two_mul hlow
        rw [hcard] at hDcard
        have hbound : D.card ≤ 2 * Fintype.card V * (j + 1) + Fintype.card V := by
          simp only [Nat.mul_add, Nat.mul_one]
          omega
        exact hbound.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      · have hne : G ≠ ⊥ := by
          intro hbot
          have hm : m = 0 := by
            rw [← hcard, edgeFinset_card, ← Nat.card_eq_fintype_card, hbot]
            simp
          omega
        obtain ⟨a, _, _⟩ := ne_bot_iff_exists_adj.mp hne
        let : Nonempty V := ⟨a⟩
        have hpow : 0 < 2 ^ (j + 1) := pow_pos (by decide) _
        obtain ⟨v, p, hp, hlength⟩ :=
          G.exists_isCycle_length_ge_of_edgeFinset_card_ge
            (d := 2 ^ (j + 1)) (by omega)
            (by rw [Nat.mul_comm, hcard]; omega)
        let C := p.toSubgraph.spanningCoe
        let R := G \ C
        have hCG : C ≤ G := p.toSubgraph.spanningCoe_le
        have hCcard : C.edgeFinset.card = p.length :=
          hp.isTrail.spanningCoe_toSubgraph_edgeFinset_card
        have hsum : R.edgeFinset.card + p.length = m := by
          rw [← hcard, ← hCcard]
          change (G \ C).edgeFinset.card + C.edgeFinset.card = G.edgeFinset.card
          rw [edgeFinset_sdiff]
          exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hCG)
        have hRlt : R.edgeFinset.card < m := by omega
        obtain ⟨D, hDpiece, hDdec, hDcard⟩ := inner R.edgeFinset.card hRlt R
          (by simp only [edgeFinset_card, ← Nat.card_eq_fintype_card])
        refine ⟨insert p.toSubgraph (promoteDecomposition sdiff_le D), ?_,
          hDdec.insert_sdiff, ?_⟩
        · intro H hH
          rcases Finset.mem_insert.mp hH with rfl | hH
          · exact Or.inl hp.connected_regular_coe_toSubgraph
          · obtain ⟨K, hK, rfl⟩ := (mem_promoteDecomposition sdiff_le D H).mp hH
            rcases hDpiece K hK with hcycle | hedge
            · left
              constructor
              · exact hcycle.1
              · intro u
                have hku := hcycle.2 ⟨u.val, u.property⟩
                rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hku ⊢
                simpa only [Subgraph.neighborSet, Subgraph.promote] using hku
            · right
              rw [Subgraph.coe_edgeFinset_card_eq_ncard] at hedge ⊢
              exact hedge
        · have hdiv : R.edgeFinset.card / 2 ^ (j + 1) + 1 ≤ m / 2 ^ (j + 1) := by
            calc
              R.edgeFinset.card / 2 ^ (j + 1) + 1 =
                  (R.edgeFinset.card + 2 ^ (j + 1)) / 2 ^ (j + 1) :=
                (Nat.add_div_right _ hpow).symm
              _ ≤ m / 2 ^ (j + 1) := Nat.div_le_div_right (by omega)
          have hins : (insert p.toSubgraph (promoteDecomposition sdiff_le D)).card ≤
              D.card + 1 := by
            simpa using Finset.card_insert_le p.toSubgraph (promoteDecomposition sdiff_le D)
          omega

open scoped Classical in
/-- With at most `n * 2 ^ (j + 1)` edges, `(2 * j + 3) * n` cycle or edge
pieces suffice. The decomposition is a finite set of subgraphs of the original graph. -/
theorem exists_cycle_edge_decomposition_card_le_dyadic (G : SimpleGraph V) (j : ℕ)
    (hedges : G.edgeFinset.card ≤ Fintype.card V * 2 ^ (j + 1)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D,
        (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ (2 * j + 3) * Fintype.card V := by
  classical
  obtain ⟨D, hDpiece, hDdec, hDcard⟩ := G.exists_cycle_edge_decomposition_card_le_potential j
  refine ⟨D, hDpiece, hDdec, ?_⟩
  have hdiv := div_pow_le_two_mul hedges
  nlinarith

open scoped Classical in
/-- The classical logarithmic bound: every finite simple graph on `n` vertices
has an exact decomposition into at most `(2 * Nat.log 2 n + 3) * n` cycles and
single edges. This includes the empty graph and is not a linear bound. -/
theorem exists_cycle_edge_decomposition_card_le_log (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D,
        (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧
      D.card ≤ (2 * Nat.log 2 (Fintype.card V) + 3) * Fintype.card V := by
  classical
  apply G.exists_cycle_edge_decomposition_card_le_dyadic (Nat.log 2 (Fintype.card V))
  calc
    G.edgeFinset.card ≤ (Fintype.card V) ^ 2 :=
      G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
    _ ≤ Fintype.card V * 2 ^ (Nat.log 2 (Fintype.card V) + 1) := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) _).le

end SimpleGraph
