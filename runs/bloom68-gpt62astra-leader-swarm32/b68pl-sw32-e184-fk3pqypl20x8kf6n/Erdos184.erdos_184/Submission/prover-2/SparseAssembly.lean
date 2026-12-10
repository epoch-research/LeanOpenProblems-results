import FormalConjecturesUtil

/-!
# Sparse-branch assembly for the linear decomposition bound

The long-cycle removal, short-circumference clustering, edge allocation to
(possibly overlapping) bags and numerical inequalities use different index
representations. This module combines their certificates into the exact
`Fin`-indexed sparse alternative required by the size recurrence.
-/

open SimpleGraph
open scoped Classical

namespace Erdos184.SparseAssembly
universe u

/-- Indices of a list need not have distinct bag contents. Keep *all* indices
in the sum, as in the quantitative DFS clustering lemma. -/
theorem sum_get {A M : Type*} [AddCommMonoid M] (B : List A) (val : A → M) :
    (∑ i : Fin B.length, val (B.get i)) = (B.map val).sum := by
  rw [← List.sum_ofFn]
  simp_rw [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map]

/-- The numerical form of a graph's sparse recurrence step. -/
def SparseCase (P : ℕ → ℝ → Prop) (c : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∃ (s : ℕ) (m : Fin s → ℕ) (w : Fin s → ℝ),
    (∀ i, 2*m i ≤ n ∧ P (m i) (w i)) ∧
    (∑ i, (m i:ℝ)) ≤ n * (1 + c/((Nat.log 2 n:ℝ) + 1)^2) ∧
    d ≤ c*n/((Nat.log 2 n:ℝ) + 1)^2 + ∑ i, w i

/-- Abstract cost on actual graphs. `hstate` lets a caller use any relation
containing the points `(card, cost)` (for example the set of realized costs).

* `remove` pays for the long cycles and leaves a bounded-circumference graph.
* `cluster` gives the DFS bag certificates specialized at the whole space.
* `allocate` assigns edges of `H` to bag-subtype graphs, without duplication.
* `hsize`, `hmass` and `hpaid` are all the numerical side conditions. -/
theorem sparse_case_of_tools
    (cost : ∀ {W : Type u} [Fintype W], SimpleGraph W → ℕ)
    (P : ℕ → ℝ → Prop)
    (hstate : ∀ {W : Type u} [Fintype W] (J : SimpleGraph W),
      P (Fintype.card W) (cost J : ℝ))
    {V : Type u} [Fintype V] (G : SimpleGraph V) (t L : ℕ) (c : ℝ)
    (remove : ∃ H : SimpleGraph V, (∀ (v : V) (p : H.Walk v v), p.IsCycle → p.length ≤ t) ∧
      cost G ≤ G.edgeFinset.card/(t+1) + cost H)
    (cluster : ∀ H : SimpleGraph V, (∀ (v : V) (p : H.Walk v v), p.IsCycle → p.length ≤ t) →
      ∃ B : List (Finset V),
        (∀ x ∈ B, x.card ≤ 2*L+t+2) ∧
        (∀ ⦃x y⦄, H.Adj x y → ∃ S ∈ B, x ∈ S ∧ y ∈ S) ∧
        (B.map Finset.card).sum * L ≤ Fintype.card V * L + Fintype.card V * (t+2))
    (allocate : ∀ (H : SimpleGraph V) (B : List (Finset V)),
      (∀ ⦃x y⦄, H.Adj x y → ∃ S ∈ B, x ∈ S ∧ y ∈ S) →
      ∃ R : Fin B.length → H.Subgraph, (∀ i, (R i).verts = (B.get i : Set V)) ∧
        cost H ≤ ∑ i, cost (R i).coe)
    (hsize : 2*(2*L+t+2) ≤ Fintype.card V)
    (hmass : ∀ {z : ℕ}, z*L ≤ Fintype.card V * L + Fintype.card V*(t+2) →
      (z:ℝ) ≤ Fintype.card V * (1+c/((Nat.log 2 (Fintype.card V):ℝ)+1)^2))
    (hpaid : ((G.edgeFinset.card/(t+1):ℕ):ℝ) ≤ c* Fintype.card V / ((Nat.log 2 (Fintype.card V):ℝ)+1)^2) :
    SparseCase P c (Fintype.card V) (cost G) := by
  classical
  obtain ⟨H,hshort, hremove⟩ := remove
  obtain ⟨B,hB,hcover,hsl⟩ := cluster H hshort
  obtain ⟨R,hverts,halloc⟩ := allocate H B hcover
  let m : Fin B.length → ℕ := fun i ↦ (B.get i).card
  let w : Fin B.length → ℝ := fun i ↦ cost (R i).coe
  refine ⟨B.length,m,w,?_,?_,?_⟩
  · intro i
    refine ⟨(Nat.mul_le_mul_left 2 (hB _ (List.get_mem B i))).trans hsize,?_⟩
    have hc : Fintype.card (R i).verts = m i :=
      (Fintype.card_congr (Equiv.setCongr (hverts i))).trans (Fintype.card_coe _)
    simpa only [w, hc] using hstate (R i).coe
  · have hh := hmass hsl
    rw [← sum_get] at hh
    push_cast at hh
    exact hh
  · have htotal : cost G ≤ G.edgeFinset.card/(t+1) + ∑ i, cost (R i).coe :=
      hremove.trans (Nat.add_le_add_left halloc _)
    have htotal' : (cost G : ℝ) ≤ ((G.edgeFinset.card/(t+1):ℕ):ℝ) + ∑ i, w i := by
      dsimp [w]; exact_mod_cast htotal
    exact htotal'.trans (add_le_add_left hpaid _)

end Erdos184.SparseAssembly
