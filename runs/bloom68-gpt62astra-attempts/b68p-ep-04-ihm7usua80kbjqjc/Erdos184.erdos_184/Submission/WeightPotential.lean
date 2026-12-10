import Submission.Interface

/-! Degree weights, their summable potential, and the cost of deleting a cycle. -/

namespace EG
open SimpleGraph Finset

noncomputable section

local notation "weightTerm" => (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ (-(1001 / 1000 : ℝ)))

variable {V : Type*} [Fintype V]

open Classical in
/-- The weight charged to a vertex of the current graph. -/
def wt (G : SimpleGraph V) (v : V) : ℝ := weightTerm (G.degree v)

open Classical in
/-- Sum the initial segment of the weight series below each vertex degree. -/
def potential (G : SimpleGraph V) : ℝ := ∑ v, ∑ j ∈ range (G.degree v), weightTerm j

/-- One constant for the potential bound, independent of the vertex type and its universe. -/
def series : ℝ := ∑' j : ℕ, weightTerm j

private theorem term_pos (j : ℕ) : 0 < weightTerm j :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos j) _

private theorem term_antitone : Antitone weightTerm := by
  intro i j hij
  apply Real.rpow_le_rpow_of_nonpos
  · exact_mod_cast Nat.succ_pos i
  · exact_mod_cast Nat.add_le_add_right hij 1
  · norm_num

private theorem term_summable : Summable weightTerm :=
  (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-(1001 / 1000 : ℝ))) 1).2
    (Real.summable_nat_rpow.2 (by norm_num))

theorem wt_pos (G : SimpleGraph V) (v : V) : 0 < wt G v := term_pos _

theorem wt_lt_one (G : SimpleGraph V) (v : V) (hv : ∃ b, G.Adj v b) : wt G v < 1 := by
  classical
  have hd := (G.degree_pos_iff_exists_adj v).2 hv
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast Nat.succ_lt_succ hd
  · norm_num

theorem potential_nonneg (G : SimpleGraph V) : 0 ≤ potential G :=
  sum_nonneg fun _ _ => sum_nonneg fun j _ => (term_pos j).le

theorem series_nonneg : 0 ≤ series := tsum_nonneg fun j => (term_pos j).le

open Classical in
theorem potential_le_series (G : SimpleGraph V) : potential G ≤ series * Fintype.card V := calc
  potential G ≤ ∑ _v : V, series := sum_le_sum fun v _ =>
    term_summable.sum_le_tsum (range (G.degree v)) fun j _ => (term_pos j).le
  _ = _ := by simp [mul_comm]

theorem potential_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {U : Type*} [Fintype U] (G : SimpleGraph U),
    potential G ≤ c * Fintype.card U :=
  ⟨series, series_nonneg, fun G => potential_le_series G⟩

private def partialPotential (n : ℕ) : ℝ := ∑ j ∈ range n, weightTerm j

private theorem partialPotential_mono : Monotone partialPotential := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) (fun j _ _ => (term_pos j).le)

open Classical in
theorem potential_mono {H G : SimpleGraph V} (h : H ≤ G) : potential H ≤ potential G :=
  sum_le_sum fun _ _ => partialPotential_mono (degree_le_of_le h)

/-- If at least one summand is removed, the first removed term already covers
    the weight evaluated at the old (higher) degree. -/
private theorem partialPotential_drop {m n : ℕ} (h : m < n) :
    partialPotential m + weightTerm n ≤ partialPotential n := calc
  _ ≤ partialPotential m + weightTerm m := add_le_add le_rfl (term_antitone h.le)
  _ = partialPotential (m + 1) := (sum_range_succ _ m).symm
  _ ≤ _ := partialPotential_mono h

open Classical in
/-- A strict degree decrease on `S` pays a weight for each vertex of `S`. -/
theorem potential_drop_of_degree_lt {H G : SimpleGraph V} (hle : H ≤ G) (S : Finset V)
    (hd : ∀ x ∈ S, H.degree x < G.degree x) :
    potential H + ∑ x ∈ S, wt G x ≤ potential G := by
  unfold potential
  rw [← sum_ite_mem_eq S (wt G), ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · exact partialPotential_drop (hd x hx)
  · rw [add_zero]
    exact partialPotential_mono (degree_le_of_le hle)

open Classical in
private theorem degree_lt_of_missing_adj {H G : SimpleGraph V} (hle : H ≤ G) {x y : V}
    (hG : G.Adj x y) (hH : ¬ H.Adj x y) : H.degree x < G.degree x := by
  have hN : H.neighborFinset x ⊆ G.neighborFinset x := fun z hz =>
    (G.mem_neighborFinset x z).2 (hle ((H.mem_neighborFinset x z).1 hz))
  exact card_lt_card ((ssubset_iff_of_subset hN).2
    ⟨y, (G.mem_neighborFinset x y).2 hG, fun hy => hH ((H.mem_neighborFinset x y).1 hy)⟩)

/-- Delete the edges of a simple cycle. Each vertex of its support loses a
    neighbor, so contributes at least its original weight to the potential drop. -/
theorem potential_drop [DecidableEq V] {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    let H := G \ p.toSubgraph.spanningCoe
    potential H + ∑ x ∈ p.support.toFinset, wt G x ≤ potential G := by
  classical
  intro H
  have hle : H ≤ G := sdiff_le
  apply potential_drop_of_degree_lt hle
  intro x hx
  obtain ⟨e, he, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).1
    (List.mem_toFinset.1 hx)
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
  have hadj : p.toSubgraph.Adj x y := Walk.adj_toSubgraph_iff_mem_edges.2 he
  exact degree_lt_of_missing_adj hle (p.toSubgraph.adj_sub hadj) (fun hy => hy.2 hadj)

end
end EG
