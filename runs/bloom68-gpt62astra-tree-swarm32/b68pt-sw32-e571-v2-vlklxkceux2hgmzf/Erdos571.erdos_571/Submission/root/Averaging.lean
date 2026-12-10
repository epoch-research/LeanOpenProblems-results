import FormalConjecturesUtil

/-! Averaging the edges incident to a prescribed vertex set. -/

open Finset SimpleGraph
namespace Erdos571

private lemma select_top_weights {V : Type*} (w : V → ℕ) (s : Finset V) (k : ℕ)
    (h : k ≤ s.card) : ∃ T ⊆ s, T.card = k ∧
      ∀ v ∈ T, ∀ u ∈ s, u ∉ T → w u ≤ w v := by
  classical
  induction k generalizing s with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx, hmax⟩ := s.exists_max_image w (card_pos.mp (by omega))
    have hk : k ≤ (s.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨T, hT, hcard, hcomp⟩ := ih (s.erase x) hk
    have hxt : x ∉ T := fun hxT ↦ notMem_erase x s (hT hxT)
    refine ⟨insert x T, insert_subset hx (hT.trans (erase_subset ..)), ?_, ?_⟩
    · rw [card_insert_of_notMem hxt, hcard]
    · intro v hv u hu hu'
      rcases mem_insert.mp hv with rfl | hv
      · exact hmax u hu
      · exact hcomp v hv u (mem_erase.mpr ⟨fun hux ↦ hu' (hux ▸ mem_insert_self ..), hu⟩)
          (fun hut ↦ hu' (mem_insert_of_mem hut))

lemma exists_finset_weight_avg {V : Type*} [Fintype V] (w : V → ℕ) {k : ℕ}
    (hk : k ≤ Fintype.card V) : ∃ T : Finset V,
      T.card = k ∧ k * (∑ v, w v) ≤ Fintype.card V * ∑ v ∈ T, w v := by
  classical
  obtain ⟨T, -, hT, hsep⟩ := select_top_weights w (univ : Finset V) k (by simpa using hk)
  refine ⟨T, hT, ?_⟩
  have hcomp : T.card * (∑ u ∈ Tᶜ, w u) ≤ Tᶜ.card * (∑ v ∈ T, w v) := calc
    T.card * (∑ u ∈ Tᶜ, w u) = ∑ v ∈ T, ∑ u ∈ Tᶜ, w u := by simp
    _ ≤ ∑ v ∈ T, ∑ u ∈ Tᶜ, w v := sum_le_sum fun v hv ↦ sum_le_sum fun u hu ↦
        hsep v hv u (mem_univ _) (mem_compl.mp hu)
    _ = Tᶜ.card * ∑ v ∈ T, w v := by rw [mul_sum]; simp
  rw [← T.sum_add_sum_compl w, ← hT, Nat.mul_add,
    ← Finset.card_add_card_compl T, Nat.add_mul]
  omega

lemma sum_weight_le_induce_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ T, ∑ y ∈ S, (if G.Adj y x then 1 else 0 : ℕ) ≤
      2 * (G.induce (↑(S ∪ T) : Set V)).edgeFinset.card := by
  let U := S ∪ T
  have hS : S ⊆ U := subset_union_left
  have hT : T ⊆ U := subset_union_right
  rw [← sum_degrees_eq_twice_card_edges]
  calc
    _ ≤ ∑ x ∈ U, ∑ y ∈ U, (if G.Adj y x then 1 else 0 : ℕ) :=
      (sum_le_sum_of_subset hT).trans <| sum_le_sum fun x _ ↦ sum_le_sum_of_subset hS
    _ = ∑ x : (↑U : Set V), ∑ y : (↑U : Set V), (if G.Adj (y:V) (x:V) then 1 else 0 : ℕ) := by
      rw [U.sum_subtype (p := fun x : V ↦ x ∈ (U : Set V)) (fun _ ↦ Iff.rfl)]
      apply sum_congr rfl
      intro x _
      exact U.sum_subtype (fun _ ↦ Iff.rfl) _
    _ = ∑ x, (G.induce (↑U : Set V)).degree x := by
      apply sum_congr rfl
      intro x _
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
      apply sum_congr rfl
      intro y _
      simp only [induce_adj, G.adj_comm (y : V) (x : V)]

lemma exists_subset_capture_darts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {k : ℕ}
    (hpos : 0 < k) (hk : k ≤ Fintype.card V) : ∃ T : Finset V,
    T.card = k ∧ (∑ v ∈ S, (G.degree v : ℝ)) ≤
      (Fintype.card V : ℝ) / k * 2 * (G.induce (↑(S ∪ T) : Set V)).edgeFinset.card := by
  classical
  let w := fun x : V ↦ ∑ y ∈ S, (if G.Adj y x then 1 else 0 : ℕ)
  obtain ⟨T, hcard, h⟩ := exists_finset_weight_avg w hk
  refine ⟨T, hcard, ?_⟩
  have ht : ∑ x, w x = ∑ y ∈ S, G.degree y := by
    dsimp [w]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  have H := h.trans <| Nat.mul_le_mul_left (Fintype.card V) (sum_weight_le_induce_edges G S T)
  rw [ht] at H
  have H' : (k:ℝ) * ∑ y ∈ S, (G.degree y : ℝ) ≤
      (Fintype.card V : ℝ) * (2 * ((G.induce (↑(S ∪ T) : Set V)).edgeFinset.card : ℝ)) :=
    by exact_mod_cast H
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hpos
  field_simp
  linarith

end Erdos571
