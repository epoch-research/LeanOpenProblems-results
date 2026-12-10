import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Keeping eligible vertices when taking a `k`-core

Peel vertices of current degree less than `k`. Erasing such a vertex loses less
than `2 * k` directed adjacencies inside the surviving set. The resulting budget
controls the *original* degrees of the removed vertices, including edges from a
removed vertex to one removed earlier.
-/

namespace Erdos184.KCore

open Classical

variable {V : Type*}

/-- The vertices of `S` in `U`, now on the vertex type of the induced graph. -/
def eligible [DecidableEq V] (S U : Finset V) : Finset (↑U : Set V) :=
  S.subtype (· ∈ U)

@[simp↓] theorem mem_eligible [DecidableEq V] {S U : Finset V} {w : (↑U : Set V)} :
    w ∈ eligible S U ↔ (w : V) ∈ S := Finset.mem_subtype

/-- Membership stated on the ambient intersection instead of the subtype. -/
theorem mem_eligible_iff_mem_inter [DecidableEq V] {S U : Finset V} {w : (↑U : Set V)} :
    w ∈ eligible S U ↔ (w : V) ∈ S ∩ U := by
  rw [mem_eligible, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨h, w.property⟩, And.left⟩

@[simp↓] theorem eligible_card [DecidableEq V] (S U : Finset V) :
    (eligible S U).card = (S ∩ U).card := by
  rw [eligible, Finset.card_subtype, Finset.filter_mem_eq_inter]

/-- Number of ordered adjacent pairs, with first vertex in `A` and second in `B`. -/
private noncomputable def arcs (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ v ∈ A, (B.filter (G.Adj v)).card

private theorem arcs_comm (G : SimpleGraph V) (A B : Finset V) :
    arcs G A B = arcs G B A := by
  change (∑ a ∈ A, (B.bipartiteAbove G.Adj a).card) = _
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card ?_
  ext a
  simp only [Finset.mem_bipartiteBelow, Finset.mem_filter, G.adj_comm a b]

-- Compare degrees even when a caller supplies different neighbor-set enumerations.
private theorem degree_eq_filter [Fintype V] (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (Finset.univ.filter (G.Adj v)).card := by
  change (G.neighborFinset v).card = _
  congr 1
  ext w
  simp

/-- Erasing a vertex deletes one row and one column; their common diagonal entry is zero. -/
private theorem arcs_erase [DecidableEq V] (G : SimpleGraph V) (A : Finset V) {a : V} (ha : a ∈ A) :
    arcs G A A = arcs G (A.erase a) (A.erase a) + 2 * (A.filter (G.Adj a)).card := by
  have row (B : Finset V) :
      arcs G (A.erase a) B + (B.filter (G.Adj a)).card = arcs G A B :=
    Finset.sum_erase_add A _ ha
  have h₁ := row A
  have h₂ := row (A.erase a)
  rw [arcs_comm G (A.erase a) A] at h₁
  have hnot : a ∉ A.filter (G.Adj a) := by simp
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem hnot] at h₂
  omega

variable [Fintype V] [DecidableEq V]

private theorem degree_induce_eq_filter (G : SimpleGraph V) (U : Finset V) (w : (↑U : Set V)) :
    (G.induce (↑U : Set V)).degree w = (U.filter (G.Adj w)).card := by
  have he : (G.induce (↑U : Set V)).neighborFinset w = eligible (G.neighborFinset w) U := by
    ext y
    simp only [mem_eligible, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, eligible_card]
  congr 1
  ext v
  simp [and_comm]

/-- Peeling does not decrease `internal arcs + 2 * k * number removed`. -/
private theorem peel (G : SimpleGraph V) (k : ℕ) (A : Finset V) :
    ∃ U : Finset V,
      arcs G A A + 2 * k * (Aᶜ).card ≤ arcs G U U + 2 * k * (Uᶜ).card ∧
      ∀ v ∈ U, k ≤ (U.filter (G.Adj v)).card := by
  by_cases h : ∀ v ∈ A, k ≤ (A.filter (G.Adj v)).card
  · exact ⟨A, le_rfl, h⟩
  obtain ⟨v, hv'⟩ := not_forall.mp h
  obtain ⟨hv, hd⟩ := Classical.not_imp.mp hv'
  obtain ⟨U, hU, hmin⟩ := peel G k (A.erase v)
  refine ⟨U, le_trans ?_ hU, hmin⟩
  have hvout : v ∉ Aᶜ := by simpa using hv
  rw [arcs_erase G A hv, Finset.compl_erase, Finset.card_insert_of_notMem hvout, Nat.mul_add,
    Nat.mul_one]
  omega
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

/-- A `k`-core for which the sum of original degrees outside the core is at most
`2 * k` times the number of vertices outside the core. -/
theorem exists_core_degree_budget (G : SimpleGraph V) (k : ℕ) :
    ∃ U : Finset V, (∑ v ∈ Uᶜ, G.degree v) ≤ 2 * k * (Uᶜ).card ∧
      ∀ w : (↑U : Set V), k ≤ (G.induce (↑U : Set V)).degree w := by
  obtain ⟨U, hU, hmin⟩ := peel G k Finset.univ
  simp only [Finset.compl_univ, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at hU
  refine ⟨U, ?_, fun w ↦ (hmin w w.property).trans_eq (degree_induce_eq_filter G U w).symm⟩
  have hrows : arcs G Uᶜ Finset.univ + arcs G U Finset.univ = arcs G Finset.univ Finset.univ :=
    Finset.sum_compl_add_sum U _
  have hmono : arcs G U U ≤ arcs G U Finset.univ :=
    Finset.sum_le_sum fun v _ ↦ Finset.card_le_card
      (Finset.filter_subset_filter (G.Adj v) (Finset.subset_univ U))
  have hdeg : arcs G Uᶜ Finset.univ = ∑ v ∈ Uᶜ, G.degree v := by
    simp only [arcs, degree_eq_filter]
  omega

/-- If `S` covers at least a third of the vertices and at most a twelfth of all vertices
are low-degree members of `S`, a `k`-core keeps at least a sixth of all vertices in `S`. -/
theorem exists_core (G : SimpleGraph V) (k : ℕ) (S : Finset V) (hk : 0 < k)
    (hs : Fintype.card V ≤ 3 * S.card)
    (hlow : 12 * (S.filter fun v ↦ G.degree v ≤ 24 * k).card ≤ Fintype.card V) :
    ∃ U : Finset V, Fintype.card V ≤ 6 * (S ∩ U).card ∧
      ∀ w : (↑U : Set V), k ≤ (G.induce (↑U : Set V)).degree w := by
  obtain ⟨U, hbudget, hmin⟩ := exists_core_degree_budget G k
  refine ⟨U, ?_, hmin⟩
  let D := S \ U
  let low := fun v : V ↦ G.degree v ≤ 24 * k
  let H := D.filter fun v ↦ ¬ low v
  have hlowD : 12 * (D.filter low).card ≤ Fintype.card V :=
    (Nat.mul_le_mul_left 12 (Finset.card_le_card
      (Finset.filter_subset_filter low (show D ⊆ S from Finset.sdiff_subset)))).trans hlow
  have hsub : H ⊆ Uᶜ := fun _ hv ↦
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
  have hcharge : (2 * k) * (12 * H.card) ≤ (2 * k) * (Uᶜ).card := calc
    _ = (2 * 12) * k * H.card := by ac_rfl
    _ = ∑ _ ∈ H, 24 * k := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ H, G.degree v := Finset.sum_le_sum fun _ hv ↦
      (lt_of_not_ge (Finset.mem_filter.mp hv).2).le
    _ ≤ ∑ v ∈ Uᶜ, G.degree v := Finset.sum_le_sum_of_subset hsub
    _ ≤ _ := hbudget
  have hhighD : 12 * H.card ≤ Fintype.card V :=
    (Nat.le_of_mul_le_mul_left hcharge (by omega)).trans (Finset.card_le_univ _)
  have hsplit : (D.filter low).card + H.card = D.card := Finset.card_filter_add_card_filter_not low
  have hD : D.card + (S ∩ U).card = S.card := Finset.card_sdiff_add_card_inter S U
  omega

/-- Version of `exists_core` also accepting caller-selected locally finite instances. -/
theorem exists_core_with_instances (G : SimpleGraph V) [G.LocallyFinite]
    [∀ U : Finset V, (G.induce (↑U : Set V)).LocallyFinite]
    (k : ℕ) (S : Finset V) (hk : 0 < k) (hs : Fintype.card V ≤ 3 * S.card)
    (hlow : 12 * (S.filter fun v ↦ G.degree v ≤ 24 * k).card ≤ Fintype.card V) :
    ∃ U : Finset V, Fintype.card V ≤ 6 * (S ∩ U).card ∧
      ∀ w : (↑U : Set V), k ≤ (G.induce (↑U : Set V)).degree w := by
  obtain ⟨U, hsize, hmin⟩ := exists_core G k S hk hs (by simpa only [degree_eq_filter] using hlow)
  exact ⟨U, hsize, by simpa only [degree_eq_filter] using hmin⟩

end Erdos184.KCore
