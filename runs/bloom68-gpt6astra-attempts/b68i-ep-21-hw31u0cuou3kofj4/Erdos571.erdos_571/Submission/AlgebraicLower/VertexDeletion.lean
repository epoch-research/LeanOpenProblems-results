import Mathlib

/-! Isolating a finite set keeps the original host and loses at most N edges per vertex. -/
noncomputable section
namespace Erdos571Lower
variable {V : Type*}

def isolate (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

theorem isolate_le (G : SimpleGraph V) (S : Finset V) : isolate G S ≤ G := fun _ _ h ↦ h.1

@[simp] theorem isolate_empty (G : SimpleGraph V) : isolate G ∅ = G := by
  ext u v
  simp [isolate]

@[simp] theorem isolate_insert (G : SimpleGraph V) [DecidableEq V] (S : Finset V) (v : V) :
    isolate G (insert v S) = (isolate G S).deleteIncidenceSet v := by
  ext u w
  simp only [isolate, SimpleGraph.deleteIncidenceSet_adj, Finset.mem_insert, not_or]
  tauto

/-- A non-subtractive count inequality, convenient for finite averaging. -/
theorem isolate_edge_bound [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Nat.card G.edgeSet ≤ Nat.card (isolate G S).edgeSet + Fintype.card V * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [isolate_insert, Finset.card_insert_of_notMem hv]
    have hc := SimpleGraph.card_edgeFinset_deleteIncidenceSet (isolate G S) v
    have hd := (isolate G S).degree_lt_card_verts v
    have he := (isolate G S).degree_le_card_edgeFinset (v := v)
    simp only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at *
    nlinarith [Nat.sub_add_cancel he]

/-- Finite averaging in its direct form, for a bad-parameter count already
proved by algebraic geometry (no auxiliary moment-gap hypothesis). -/
theorem exists_large_retained {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (G : Ω → SimpleGraph V) [Fintype V] (S : Ω → Finset V)
    (E B : ℝ)
    (he : Fintype.card Ω * E ≤ ∑ w, (Nat.card (G w).edgeSet : ℝ))
    (hb : (∑ w, ((S w).card : ℝ)) ≤ Fintype.card Ω * B) :
    ∃ w, E - Fintype.card V * B ≤ (Nat.card (isolate (G w) (S w)).edgeSet : ℝ) := by
  classical
  have hs : (∑ _w : Ω, (E - Fintype.card V * B)) ≤
      ∑ w, (Nat.card (isolate (G w) (S w)).edgeSet : ℝ) := by
    have hc : ∑ w, (Nat.card (G w).edgeSet : ℝ) ≤
        ∑ w, (Nat.card (isolate (G w) (S w)).edgeSet : ℝ) +
          Fintype.card V * ∑ w, ((S w).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w _
      exact_mod_cast isolate_edge_bound (G w) (S w)
    have hl := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  exact ⟨w, hw⟩

end Erdos571Lower
