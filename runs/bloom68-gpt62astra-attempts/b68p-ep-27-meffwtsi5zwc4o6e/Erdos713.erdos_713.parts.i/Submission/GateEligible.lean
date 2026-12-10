import Submission.TrimSmall
import Submission.Gate

/-! Eligibility of the gates for a universal power law, and attainment of their extremal numbers. -/

namespace E713
open Filter SimpleGraph

open scoped Classical in
/-- The anchor–center edges for the first two line flags are distinct, even at `k = 0`. -/
private theorem gate_two_le_card_edges (k : ℕ) : 2 ≤ (Gate.graph k).edgeFinset.card := by
  let edge (i : Fin 8) : Sym2 (Gate.Vertex k) := s(Gate.anchor (.inl i), Gate.center (.inl i))
  have mem (i : Fin 8) : edge i ∈ (Gate.graph k).edgeFinset :=
    mem_edgeFinset.mpr
      (show (Gate.graph k).Adj (Gate.anchor (.inl i)) (Gate.center (.inl i)) from rfl)
  have ne : edge 0 ≠ edge 1 := by simp [edge, Gate.anchor, Gate.center]
  -- Apply the cardinality criterion without evaluating the gate's edge finset.
  generalize (Gate.graph k).edgeFinset = E at mem ⊢
  exact Finset.one_lt_card.mpr ⟨_, mem 0, _, mem 1, ne⟩

open scoped Classical in
/-- Specialize the universal power law on finite bipartite graphs to a gate. -/
theorem gate_equivalent_of_universal
    (h : ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α))
    (k : ℕ) (_hk : 100 ≤ k) :
    ∃ α c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (Gate.graph k) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
  let H : SimpleGraph (Fin (Fintype.card (Gate.Vertex k))) := (Gate.graph k).overFin rfl
  let e : Gate.graph k ≃g H := (Gate.graph k).overFinIso rfl
  have hb : H.IsBipartite := Colorable.of_hom e.symm.toHom (Gate.bip k)
  have he : 2 ≤ H.edgeFinset.card := e.card_edgeFinset_eq ▸ gate_two_le_card_edges k
  obtain ⟨α, c, _, hc, hpow⟩ := h _ H hb he
  exact ⟨α, c, hc, by simpa only [extremalNumber_congr_right e.symm] using hpow⟩

/-- At every order a free host realizes twice the gate's extremal number in arcs. -/
theorem exists_gate_extremizer (k n : ℕ) :
    ∃ G : SimpleGraph (Fin n), (Gate.graph k).Free G ∧
      arcs G = 2 * extremalNumber n (Gate.graph k) := by
  classical
  have hne : Gate.graph k ≠ ⊥ :=
    edgeFinset_nonempty.mp (Finset.card_pos.mp (zero_lt_two.trans_le (gate_two_le_card_edges k)))
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) hne
  refine ⟨G, hG.prop, ?_⟩
  rw [Trim.arcs_twice_edges, card_edgeFinset_of_isExtremal_free hG, Fintype.card_fin]

end E713
