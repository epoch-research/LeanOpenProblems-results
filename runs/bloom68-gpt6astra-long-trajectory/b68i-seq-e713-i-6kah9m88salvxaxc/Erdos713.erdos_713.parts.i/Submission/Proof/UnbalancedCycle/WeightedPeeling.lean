import Submission.Proof.UnbalancedCycle.Paths
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Asymmetric paid peeling on the original carrier. A vertex has one weight,
and it can be charged only when its current incidence set is deleted. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u} [Fintype V]
noncomputable section
open scoped Classical

/-- A spanning core with arbitrary vertex-dependent natural thresholds. The
loss uses a single sum over the original support, including neither repeated
charges nor new carrier copies. -/
theorem exists_weighted_core (G : SimpleGraph V) (k : V → ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v, H.degree v = 0 ∨ k v ≤ H.degree v) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + ∑ v ∈ G.support.toFinset, k v := by
  have aux : ∀ n (G : SimpleGraph V), G.support.toFinset.card ≤ n →
      ∃ H : SimpleGraph V, H ≤ G ∧
        (∀ v, H.degree v = 0 ∨ k v ≤ H.degree v) ∧
        G.edgeFinset.card ≤ H.edgeFinset.card + ∑ v ∈ G.support.toFinset, k v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hn
      by_cases hlow : ∃ v, 0 < G.degree v ∧ G.degree v < k v
      · obtain ⟨v, hvpos, hvlow⟩ := hlow
        have hv : v ∈ G.support := (G.degree_pos_iff_mem_support v).mp hvpos
        let K := G.deleteIncidenceSet v
        have hsub : K.support.toFinset ⊆ G.support.toFinset := by
          exact Set.toFinset_subset_toFinset.mpr (SimpleGraph.support_mono (G.deleteIncidenceSet_le v))
        have hvnot : v ∉ K.support.toFinset := by
          intro h
          exact (G.support_deleteIncidenceSet_subset v (Set.mem_toFinset.mp h)).2 rfl
        have hins : insert v K.support.toFinset ⊆ G.support.toFinset := by
          exact insert_subset (Set.mem_toFinset.mpr hv) hsub
        have hlt : K.support.toFinset.card < n := by
          have hc := card_le_card hins
          rw [card_insert_of_notMem hvnot] at hc
          omega
        obtain ⟨H, hHK, hcore, hpaid⟩ := ih K.support.toFinset.card hlt K (by
          simp only [Set.toFinset_card, ← Nat.card_eq_fintype_card]
          exact le_rfl)
        refine ⟨H, hHK.trans (G.deleteIncidenceSet_le v), hcore, ?_⟩
        have hsum : (∑ w ∈ K.support.toFinset, k w) + k v ≤
            ∑ w ∈ G.support.toFinset, k w := by
          calc
            _ = ∑ w ∈ insert v K.support.toFinset, k w := by
              rw [sum_insert hvnot, Nat.add_comm]
            _ ≤ _ := sum_le_sum_of_subset hins
        have he : K.edgeFinset.card = G.edgeFinset.card - G.degree v :=
          G.card_edgeFinset_deleteIncidenceSet v
        have hd := G.degree_le_card_edgeFinset (v := v)
        simp only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at he hd hpaid ⊢
        simp only [← Set.toFinite_toFinset] at hpaid hsum ⊢
        omega
      · refine ⟨G, le_rfl, ?_, by omega⟩
        intro v
        by_contra! h
        exact hlow ⟨v, Nat.pos_of_ne_zero h.1, h.2⟩
  exact aux _ G le_rfl

/-- Two named shore thresholds, both paid against their own original vertex
sets. This is one weighted budget, not two copies of the whole carrier. -/
theorem exists_shore_core (G : SimpleGraph V) (U W : Finset V) (a b : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ v ∈ U, 0 < H.degree v → 32 * a ≤ H.degree v) ∧
      (∀ v ∈ W, 0 < H.degree v → 32 * b ≤ H.degree v) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + 32 * a * U.card + 32 * b * W.card := by
  let k : V → ℕ := fun v => (if v ∈ U then 32 * a else 0) + (if v ∈ W then 32 * b else 0)
  obtain ⟨H, hHG, hcore, hpaid⟩ := exists_weighted_core G k
  refine ⟨H, hHG, ?_, ?_, ?_⟩
  · intro v hv hp
    have h := (hcore v).resolve_left (Nat.ne_of_gt hp)
    have hk : 32 * a ≤ k v := by simp [k, hv]
    exact hk.trans h
  · intro v hv hp
    have h := (hcore v).resolve_left (Nat.ne_of_gt hp)
    have hk : 32 * b ≤ k v := by simp [k, hv]
    exact hk.trans h
  · have hsum : (∑ v ∈ G.support.toFinset, k v) ≤ 32 * a * U.card + 32 * b * W.card := by
      calc
        _ ≤ ∑ v : V, k v := sum_le_sum_of_subset (subset_univ _)
        _ = _ := by simp [k, sum_add_distrib, Nat.mul_comm]
    omega

end
end UnbalancedCycle
