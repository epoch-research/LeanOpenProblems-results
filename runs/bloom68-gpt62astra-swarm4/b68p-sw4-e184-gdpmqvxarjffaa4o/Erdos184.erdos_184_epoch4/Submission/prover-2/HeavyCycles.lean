import Submission.Retirement

/-! # Deletion of cycles of large vertex weight

A cycle charges twice its vertex weight to the weighted degree sum. Thus a budget of
`2 * η * K` allows us to delete all heavy cycles at decomposition cost at most `K`.
-/

namespace Erdos184

open SimpleGraph

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {v : V} {p : F.Walk v v}

open scoped Classical in
private theorem cycle_degree (hp : p.IsCycle) (x : V) :
    p.toSubgraph.degree x = if x ∈ p.support.toFinset then 2 else 0 := by
  by_cases hx : x ∈ p.support.toFinset
  · rw [if_pos hx, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hx)
  · rw [if_neg hx]
    exact Subgraph.degree_of_notMem_verts fun h ↦
      hx (List.mem_toFinset.mpr (p.mem_verts_toSubgraph.mp h))

/-- The spanning simple graph of a single cycle costs one piece. The piece itself is on
its actual vertices, not the isolated vertices added by `spanningCoe`. -/
theorem costLE_cycle_spanningCoe (hp : p.IsCycle) : CostLE p.toSubgraph.spanningCoe 1 := by
  classical
  let H : p.toSubgraph.spanningCoe.Subgraph :=
    { p.toSubgraph with adj_sub := fun h ↦ h }
  refine ⟨{H}, ?_, ?_, by simp⟩
  · intro J hJ
    obtain rfl := Finset.mem_singleton.mp hJ
    change Good p.toSubgraph.coe
    refine Or.inl ⟨p.toSubgraph_connected.coe, fun x ↦ ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.property)
  · constructor
    · simp
    · simpa using (show H.edgeSet = p.toSubgraph.spanningCoe.edgeSet from rfl)

open scoped Classical in
private noncomputable def degreeWeight (F : SimpleGraph V) (μ : V → ℝ) : ℝ :=
  ∑ x, (F.degree x : ℝ) * μ x

open scoped Classical in
private theorem degreeWeight_split (μ : V → ℝ) {C : SimpleGraph V} (hle : C ≤ F) :
    degreeWeight (F \ C) μ + degreeWeight C μ = degreeWeight F μ := by
  unfold degreeWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hs : C.neighborFinset x ⊆ F.neighborFinset x := fun w hw ↦
    (F.mem_neighborFinset x w).mpr (hle ((C.mem_neighborFinset x w).mp hw))
  have hd : (F \ C).degree x + C.degree x = F.degree x := by
    simpa only [degree, neighborFinset_sdiff] using Finset.card_sdiff_add_card_eq_card hs
  simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hd ⊢
  rw [← add_mul, ← Nat.cast_add, hd]

open scoped Classical in
private theorem cycle_charge (hp : p.IsCycle) (μ : V → ℝ) :
    degreeWeight (F \ p.toSubgraph.spanningCoe) μ + 2 * ∑ x ∈ p.support.toFinset, μ x =
      degreeWeight F μ := by
  have hC : degreeWeight p.toSubgraph.spanningCoe μ = 2 * ∑ x ∈ p.support.toFinset, μ x := by
    have h (x : V) : (p.toSubgraph.spanningCoe.degree x : ℝ) * μ x =
        if x ∈ p.support.toFinset then 2 * μ x else 0 := by
      rw [Subgraph.degree_spanningCoe, cycle_degree hp]
      split <;> simp_all
    simp only [degreeWeight, h, Finset.sum_ite_mem_eq, Finset.mul_sum]
  rw [← hC]
  exact degreeWeight_split μ p.toSubgraph.spanningCoe_le

open scoped Classical in
private theorem delete_heavy_cycles_of_nonneg (F : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ v, 0 ≤ μ v) (η : ℝ) (hη : 0 ≤ η) (K : ℕ)
    (hb : degreeWeight F μ ≤ 2 * η * K) :
    ∃ P : SimpleGraph V, P ≤ F ∧ CostLE P K ∧ ∀ (v : V) (p : (F \ P).Walk v v),
      p.IsCycle → (∑ x ∈ p.support.toFinset, μ x) ≤ η := by
  induction K using Nat.strong_induction_on generalizing F with
  | h K ih =>
    by_cases hex : ∃ (v : V) (p : F.Walk v v), p.IsCycle ∧ η < ∑ x ∈ p.support.toFinset, μ x
    · obtain ⟨v, p, hp, hmass⟩ := hex
      let C := p.toSubgraph.spanningCoe
      have hcharge : degreeWeight (F \ C) μ + 2 * ∑ x ∈ p.support.toFinset, μ x =
          degreeWeight F μ := cycle_charge hp μ
      cases K with
      | zero =>
        have hnon : 0 ≤ degreeWeight (F \ C) μ :=
          Finset.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (hμ x)
        simp only [Nat.cast_zero, mul_zero] at hb
        linarith
      | succ k =>
        have hb' : degreeWeight (F \ C) μ ≤ 2 * η * k := by
          rw [Nat.cast_succ] at hb
          linarith
        obtain ⟨Q, hQ, hcQ, hlight⟩ := ih k (Nat.lt_succ_self k) (F \ C) hb'
        refine ⟨C ⊔ Q, sup_le p.toSubgraph.spanningCoe_le (hQ.trans sdiff_le), ?_, ?_⟩
        · have hdis : Disjoint C Q := disjoint_sdiff_self_right.mono_right hQ
          simpa only [Nat.add_comm 1] using (costLE_cycle_spanningCoe hp).sup hcQ hdis
        · rw [← sdiff_sdiff_left]
          exact hlight
    · refine ⟨⊥, bot_le, CostLE.bot.mono (Nat.zero_le _), ?_⟩
      rw [sdiff_bot]
      exact fun v p hp ↦ le_of_not_gt fun h ↦ hex ⟨v, p, hp, h⟩

open scoped Classical in
/-- Delete a graph of cost at most `K` so that every residual cycle has weight at most `η`. -/
theorem delete_heavy_cycles (F : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (η : ℝ) (hη : 0 < η) (K : ℕ) (hb : (∑ x, (F.degree x : ℝ) * μ x) ≤ 2 * η * K) :
    ∃ P : SimpleGraph V, P ≤ F ∧ CostLE P K ∧ ∀ (v : V) (p : (F \ P).Walk v v),
      p.IsCycle → (∑ x ∈ p.support.toFinset, μ x) ≤ η :=
  delete_heavy_cycles_of_nonneg F μ hμ η hη.le K hb

open scoped Classical in
/-- If `F` has at most `t * K` edges, one can delete pieces of total cost at most `K`
so that every remaining simple cycle has at most `t` distinct vertices. -/
theorem delete_long_cycles (F : SimpleGraph V) (t K : ℕ) (hE : F.edgeFinset.card ≤ t * K) :
    ∃ P : SimpleGraph V, P ≤ F ∧ CostLE P K ∧ ∀ (v : V) (p : (F \ P).Walk v v),
      p.IsCycle → p.support.toFinset.card ≤ t := by
  have hsum : (∑ x, F.degree x) ≤ 2 * t * K := calc
    _ = 2 * F.edgeFinset.card := by
      simpa only [← card_neighborSet_eq_degree, edgeFinset, Set.toFinset_card,
        Set.fintypeCard_eq_ncard] using F.sum_degrees_eq_twice_card_edges
    _ ≤ 2 * (t * K) := Nat.mul_le_mul_left 2 hE
    _ = _ := (Nat.mul_assoc ..).symm
  have hb : degreeWeight F (fun _ ↦ 1) ≤ 2 * (t : ℝ) * K := by
    simp only [degreeWeight, mul_one]
    exact_mod_cast hsum
  obtain ⟨P, hP, hcost, hlight⟩ := delete_heavy_cycles_of_nonneg F (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) t (Nat.cast_nonneg t) K hb
  refine ⟨P, hP, hcost, fun v p hp ↦ ?_⟩
  have h := hlight v p hp
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end Erdos184
