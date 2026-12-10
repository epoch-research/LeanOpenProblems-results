import Submission.Retirement

/-!
# Retirement from a maximum cut

The larger side of a maximum cut contains at least half the vertices. Every vertex on
that side has at least as many neighbors outside as inside: otherwise moving it across
would increase the cut. A partial retirement bound on such a side therefore gives a
retirement step on the whole graph.
-/

namespace Erdos184

universe u

variable {V : Type u}

open scoped Classical in
private theorem card_interedges_swap (G : SimpleGraph V) (S T : Finset V) :
    (G.interedges S T).card = (G.interedges T S).card :=
  have := G.symm
  Rel.card_interedges_comm S T

variable [Fintype V]

open scoped Classical in
private theorem card_interedges_insert_left (G : SimpleGraph V) (S T : Finset V) {v : V}
    (hv : v ∉ S) : (G.interedges (insert v S) T).card =
      (G.neighborFinset v ∩ T).card + (G.interedges S T).card := by
  classical
  have split : G.interedges (insert v S) T = G.interedges {v} T ∪ G.interedges S T := by
    ext e
    simp only [Finset.mem_union, G.mem_interedges_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have row : G.interedges {v} T = {v} ×ˢ (G.neighborFinset v ∩ T) := by
    ext ⟨a, b⟩
    simp only [G.mem_interedges_iff, Finset.mem_singleton, Finset.mem_product, Finset.mem_inter,
      G.mem_neighborFinset]
    exact and_congr_right fun h ↦ by cases h; exact and_comm
  rw [split, Finset.card_union_of_disjoint
    (G.interedges_disjoint_left (Finset.disjoint_singleton_left.mpr hv) T), row]
  simp

open scoped Classical in
private theorem neighbor_bound_of_maxcut (G : SimpleGraph V) {X : Finset V}
    (hX : ∀ Y : Finset V, (G.interedges Y Yᶜ).card ≤ (G.interedges X Xᶜ).card)
    (v : V) (hv : v ∈ X) : (G.neighborFinset v ∩ X).card ≤ (G.neighborFinset v \ X).card := by
  classical
  -- Edges from `X.erase v` to `Xᶜ` occur in both cuts. Only those incident to `v` change.
  have before := card_interedges_insert_left G (X.erase v) Xᶜ (Finset.notMem_erase v X)
  rw [Finset.insert_erase hv, ← Finset.sdiff_eq_inter_compl] at before
  have move := hX (X.erase v)
  rw [Finset.compl_erase, card_interedges_swap G (X.erase v) _,
    card_interedges_insert_left G Xᶜ (X.erase v) (Finset.notMem_compl.mpr hv),
    card_interedges_swap G Xᶜ (X.erase v), ← Finset.erase_inter_comm,
    Finset.erase_eq_of_notMem (G.notMem_neighborFinset_self v), before] at move
  exact Nat.le_of_add_le_add_right move

open scoped Classical in
/-- Some side of size at least half has, at each of its vertices, at least as many
neighbors outside as inside. This includes graphs on the empty vertex type. -/
theorem exists_half_size_local_maxcut (G : SimpleGraph V) :
    ∃ X : Finset V, Fintype.card V ≤ 2 * X.card ∧
      ∀ v ∈ X, (G.neighborFinset v ∩ X).card ≤ (G.neighborFinset v \ X).card := by
  classical
  obtain ⟨X, hX⟩ := Finite.exists_max (fun Y : Finset V ↦ (G.interedges Y Yᶜ).card)
  by_cases hsize : Fintype.card V ≤ 2 * X.card
  · exact ⟨X, hsize, neighbor_bound_of_maxcut G hX⟩
  · refine ⟨Xᶜ, ?_, neighbor_bound_of_maxcut G ?_⟩
    · have := Finset.card_add_card_compl X
      omega
    · intro Y
      rw [compl_compl, card_interedges_swap G Xᶜ X]
      exact hX Y

open scoped Classical in
/-- On a side `X` whose vertices each have at least as many outside as inside neighbors,
retire a subset `A` with `X.card ≤ r * A.card`, paying for all edges internal to `A`.
The paid graph need not be supported on `A`. -/
def PartialReservoirBound (c r : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (X : Finset V),
    (∀ v ∈ X, (G.neighborFinset v ∩ X).card ≤ (G.neighborFinset v \ X).card) →
      ∃ A : Finset V, A ⊆ X ∧ X.card ≤ r * A.card ∧
        ∃ P : SimpleGraph V, P ≤ G ∧ CostLE P (c * Fintype.card V) ∧
          ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → P.Adj x y

/-- Apply the partial reservoir bound to the large side of a maximum cut. Only the
size factor doubles; the decomposition budget is unchanged. -/
theorem PartialReservoirBound.retirementStep {c r : ℕ} (h : PartialReservoirBound.{u} c r) :
    RetirementStep.{u} c (2 * r) := by
  classical
  intro V _ _ G
  obtain ⟨X, hX, hlocal⟩ := exists_half_size_local_maxcut G
  obtain ⟨A, _, hA, P, hPG, hcost, hcover⟩ := h G X hlocal
  refine ⟨(A : Set V), P, hPG, ?_, hcost, fun {x y} hx hy ↦ hcover x hx y hy⟩
  calc
    Fintype.card V ≤ 2 * X.card := hX
    _ ≤ 2 * (r * A.card) := Nat.mul_le_mul_left 2 hA
    _ = _ := by simp [Nat.mul_assoc]

end Erdos184
