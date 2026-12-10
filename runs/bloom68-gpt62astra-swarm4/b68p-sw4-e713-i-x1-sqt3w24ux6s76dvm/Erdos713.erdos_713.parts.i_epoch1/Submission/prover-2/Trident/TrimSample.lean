import Submission.Trident.TrimDegree

/-!
# Deterministic sampling of an induced subgraph for the hereditary tail estimate

For `A` of size `u`, choose the `u` vertices with the largest number of neighbors in `A`.
Call that set `B`; it may overlap `A`. The induced subgraph on `A ∪ B` bounds the average
incidence count. This is a deterministic replacement for sampling `u` extra vertices,
and it does not require `2u ≤ n`.
-/

namespace Trident.Trim
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

private theorem top_slice (f : V → ℕ) (u : ℕ) (hu : u ≤ Fintype.card V) :
    ∃ B : Finset V, B.card = u ∧ ∀ x ∉ B, ∀ y ∈ B, f x ≤ f y := by
  classical
  induction u with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ u ih =>
    obtain ⟨B,hB,hsep⟩ := ih (by omega)
    have hb : Bᶜ.Nonempty := card_pos.mp (by rw [card_compl,hB]; omega)
    obtain ⟨z,hz,hmax⟩ := exists_max_image _ f hb
    refine ⟨insert z B,by simp [mem_compl.mp hz,hB],?_⟩
    intro x hx y hy
    have hxb : x ∉ B := fun hh => hx (mem_insert_of_mem hh)
    rcases mem_insert.mp hy with rfl | hy
    · exact hmax _ (mem_compl.mpr hxb)
    · exact hsep _ hxb _ hy

/-- Some `u`-slice captures at least the average share of the total weight. -/
theorem exists_dense_slice (f : V → ℕ) (u : ℕ) (hu : u ≤ Fintype.card V) :
    ∃ B : Finset V, B.card = u ∧ u * (∑ x, f x) ≤ Fintype.card V * ∑ x ∈ B, f x := by
  classical
  obtain ⟨B,rfl,hB⟩ := top_slice f u hu
  refine ⟨B,rfl,?_⟩
  have hrow (x : V) (hx : x ∈ Bᶜ) : B.card*f x ≤ ∑ y ∈ B, f y := by
    simpa using sum_le_sum (fun y hy => hB x (mem_compl.mp hx) y hy)
  have hc := sum_le_sum hrow
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hc
  rw [← sum_compl_add_sum B f,mul_add]
  have heq : Fintype.card V = Bᶜ.card + B.card := by rw [card_compl]; have := card_le_univ B; omega
  conv_rhs => rw [heq, add_mul]
  exact Nat.add_le_add_right hc _

open Classical in
private theorem incidences_eq (G : SimpleGraph V) (A : Finset V) :
    (∑ x, (G.neighborFinset x ∩ A).card) = ∑ a ∈ A, G.degree a := by
  classical
  have h (x : V) : G.neighborFinset x ∩ A = A.filter (fun a => G.Adj a x) := by
    ext a; simp [G.adj_comm a, and_comm]
  simp_rw [h, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [← G.neighborFinset_eq_filter]

open Classical in
private theorem incidences_le_induced (G : SimpleGraph V) (A B : Finset V) :
    (∑ x ∈ B, (G.neighborFinset x ∩ A).card) ≤
      2 * (G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card := by
  classical
  let S := A ∪ B
  have hd (v : (S : Set V)) : (G.induce (S : Set V)).degree v = (G.neighborFinset v ∩ S).card := by
    have h := congrArg card (G.map_neighborFinset_induce (s := (S : Set V)) v)
    simp only [card_map,card_neighborFinset_eq_degree,Finset.toFinset_coe] at h
    convert! h using 2
  rw [← sum_degrees_eq_twice_card_edges]
  change _ ≤ ∑ v : (S : Set V), (G.induce (S : Set V)).degree v
  simp_rw [hd]
  have hc := sum_coe_sort S (fun x => (G.neighborFinset x ∩ S).card)
  have he : (∑ v : (S : Set V), (G.neighborFinset v ∩ S).card) = _ := hc
  rw [he]
  calc
    _ ≤ ∑ x ∈ B, (G.neighborFinset x ∩ S).card := by
      apply sum_le_sum; intro x _; apply card_le_card
      exact fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).1, mem_union_left _ (mem_inter.mp hy).2⟩
    _ ≤ _ := sum_le_sum_of_subset subset_union_right

open Classical in
/-- Bound the incidences from `A` using one induced sample on at most `2 |A|` vertices. -/
theorem exists_incident_sample (G : SimpleGraph V) (A : Finset V) :
    ∃ S : Finset V, S.card ≤ 2*A.card ∧
      A.card*(∑ v ∈ A, G.degree v) ≤ Fintype.card V * (2*(G.induce (S : Set V)).edgeFinset.card) := by
  classical
  obtain ⟨B,hB,h⟩ := exists_dense_slice (fun v => (G.neighborFinset v ∩ A).card) A.card (card_le_univ A)
  rw [incidences_eq] at h
  exact ⟨A ∪ B,by have := card_union_le A B; omega,
    h.trans (Nat.mul_le_mul_left _ (incidences_le_induced G A B))⟩

end Trident.Trim
