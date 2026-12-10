import Mathlib

/-! # Controlling edges lost by deleting exceptional vertices -/

namespace Erdos571.Regular

open Finset

variable {V : Type*} [Fintype V]

/-- If the vertices fit into `T` blocks of size at most `m`, then deleting at most
`m` exceptional vertices loses at most the sum of the induced edge counts on `T` sets
of size at most `2 * m`. -/
theorem small_cover [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    {m T : ℕ} (hN : Fintype.card V ≤ m * T) (hs : s.card ≤ m) :
    ∃ A : Fin T → Finset V, (∀ i, (A i).card ≤ 2 * m) ∧
      G.edgeFinset.card ≤ (G.induce ((sᶜ : Finset V) : Set V)).edgeFinset.card +
        ∑ i, (G.induce (A i : Set V)).edgeFinset.card := by
  obtain ⟨f⟩ : Nonempty (V ↪ Fin T × Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hN)
  let B (i : Fin T) := univ.filter fun v : V => (f v).1 = i
  have hB (i : Fin T) : (B i).card ≤ m := by
    calc
      (B i).card ≤ (univ : Finset (Fin m)).card := by
        apply card_le_card_of_injOn (fun v => (f v).2) (fun _ _ => mem_univ _)
        intro u hu v hv h
        have hu' : (f u).1 = i := (mem_filter.mp hu).2
        have hv' : (f v).1 = i := (mem_filter.mp hv).2
        exact f.injective (Prod.ext (hu'.trans hv'.symm) h)
      _ = m := by simp
  let A (i : Fin T) := s ∪ B i
  refine ⟨A, fun i => (card_union_le _ _).trans ?_, ?_⟩
  · simpa only [two_mul] using add_le_add hs (hB i)
  let E (b : Finset V) := G.edgeFinset.filter fun e => e.toFinset ⊆ b
  have hE (b : Finset V) : (E b).card = (G.induce (b : Set V)).edgeFinset.card :=
    SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := G) b
  -- An edge touching `s` is covered by adjoining the block of its other endpoint.
  have hcover : G.edgeFinset ⊆ E sᶜ ∪ univ.biUnion (fun i => E (A i)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_union, mem_biUnion]
      by_cases hu : u ∈ s
      · right
        refine ⟨(f v).1, mem_univ _, mem_filter.mpr ⟨he, ?_⟩⟩
        simp [Sym2.toFinset_mk_eq, insert_subset_iff, A, B, hu]
      by_cases hv : v ∈ s
      · right
        refine ⟨(f u).1, mem_univ _, mem_filter.mpr ⟨he, ?_⟩⟩
        simp [Sym2.toFinset_mk_eq, insert_subset_iff, A, B, hv]
      · exact Or.inl (mem_filter.mpr ⟨he, by simp [Sym2.toFinset_mk_eq, insert_subset_iff, hu, hv]⟩)
  calc
    G.edgeFinset.card ≤ (E sᶜ ∪ univ.biUnion (fun i => E (A i))).card := card_le_card hcover
    _ ≤ (E sᶜ).card + (univ.biUnion (fun i => E (A i))).card := card_union_le _ _
    _ ≤ (E sᶜ).card + ∑ i, (E (A i)).card := Nat.add_le_add_left card_biUnion_le _
    _ = _ := by simp_rw [hE]

/-- Markov's bound for vertex degrees, in multiplication form (valid also at `D = 0`). -/
theorem card_high_degree (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    (univ.filter fun v => D < G.degree v).card * D ≤ 2 * G.edgeFinset.card := by
  let H := univ.filter fun v => D < G.degree v
  calc
    H.card * D = ∑ _v ∈ H, D := by simp
    _ ≤ ∑ v ∈ H, G.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, G.degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := G.sum_degrees_eq_twice_card_edges

end Erdos571.Regular
