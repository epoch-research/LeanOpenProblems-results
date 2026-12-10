import Mathlib

/-! # Attainment and relabeling of extremal numbers -/

namespace NonFano

open Filter SimpleGraph

variable {W : Type*}

open scoped Classical in
/-- A nonempty forbidden edge set ensures that the extremal number is attained,
even at order zero. The witness uses the same classical adjacency decision in
its edge count as in the statement, with no additional instance to unpack. -/
theorem exists_attaining (H : SimpleGraph W) (hne : H ≠ ⊥) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), H.Free G ∧ G.edgeFinset.card = extremalNumber n H := by
  obtain ⟨G, i, h⟩ := exists_isExtremal_free (V := Fin n) hne
  have hi : i = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  subst i
  exact ⟨G, by simpa only [Fintype.card_fin] using isExtremal_free_iff.mp h⟩

open scoped Classical in
/-- A finite bipartite counterexample can be given on any vertex type, with any
finite enumeration of its edges. Relabeling it onto `Fin` preserves its extremal
number at every order. -/
theorem no_universal_of_counterexample [Finite W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (hbip : H.IsBipartite) (hedges : 2 ≤ H.edgeFinset.card)
    (hno : ¬ ∃ α c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro hall
  -- Keep the relabeled graph abstract so its edge finset uses the instance in `hall`.
  obtain ⟨q, G, ⟨i⟩⟩ : ∃ (q : ℕ) (G : SimpleGraph (Fin q)), Nonempty (H ≃g G) := by
    let _ : Fintype W := Fintype.ofFinite W
    let e := Fintype.equivFin W
    exact ⟨_, H.map e, ⟨Iso.map e H⟩⟩
  obtain ⟨α, c, _, hc, hfit⟩ := hall q G ((colorable_congr i).mp hbip)
    (hedges.trans_eq i.card_edgeFinset_eq)
  apply hno
  refine ⟨α, c, hc, ?_⟩
  simpa only [extremalNumber_congr_right i.symm] using hfit

end NonFano
