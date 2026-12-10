import Submission.EG.GlobalDefs

/-! # Degree energy and the cost of deleting a cycle -/

open SimpleGraph
open scoped Classical

namespace Research184

universe u

variable {V : Type u} [Fintype V]

private theorem weight_nonneg (d : ℕ) : 0 ≤ weight d :=
  Real.rpow_nonneg (Nat.cast_nonneg d) _

private noncomputable def degreeBudget (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, weight (i + 1)

private theorem degreeBudget_nonneg (d : ℕ) : 0 ≤ degreeBudget d :=
  Finset.sum_nonneg fun i _ => weight_nonneg (i + 1)

private theorem degreeBudget_mono : Monotone degreeBudget :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => weight_nonneg (i + 1))

theorem energy_nonneg (G : SimpleGraph V) : 0 ≤ energy G :=
  Finset.sum_nonneg fun v _ => degreeBudget_nonneg (G.degree v)

theorem energy_bounded : ∃ L : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    energy G ≤ (L : ℝ) * Fintype.card V := by
  have hw : Summable weight :=
    Real.summable_nat_rpow.mpr (by norm_num : -(101 / 100 : ℝ) < -1)
  have hs := (summable_nat_add_iff (f := weight) 1).mpr hw
  obtain ⟨L, hL⟩ := exists_nat_ge (∑' i : ℕ, weight (i + 1))
  refine ⟨L, ?_⟩
  intro W _ G
  calc
    energy G ≤ ∑ _ : W, (L : ℝ) := Finset.sum_le_sum fun v _ =>
      (hs.sum_le_tsum (Finset.range (G.degree v)) (fun i _ => weight_nonneg (i + 1))).trans hL
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem energy_mono {G H : SimpleGraph V} (h : G ≤ H) : energy G ≤ energy H :=
  Finset.sum_le_sum fun v _ => degreeBudget_mono (degree_le_of_le (v := v) h)

theorem energy_induce (G : SimpleGraph V) (s : Set V) : energy (G.induce s) ≤ energy G := by
  calc
    energy (G.induce s) ≤ ∑ v : s, degreeBudget (G.degree (v : V)) :=
      Finset.sum_le_sum fun v _ => degreeBudget_mono ((Copy.induce G s).degree_le v)
    _ = ∑ v ∈ s.toFinset, degreeBudget (G.degree v) :=
      Finset.sum_set_coe (f := fun v => degreeBudget (G.degree v)) s
    _ ≤ energy G := Finset.sum_le_univ_sum_of_nonneg fun v => degreeBudget_nonneg (G.degree v)

private theorem weight_add_degreeBudget_le {m d : ℕ} (h : m < d) :
    weight d + degreeBudget m ≤ degreeBudget d := by
  cases d with
  | zero => omega
  | succ k =>
    calc
      weight (k + 1) + degreeBudget m ≤ weight (k + 1) + degreeBudget k :=
        add_le_add le_rfl (degreeBudget_mono (Nat.le_of_lt_succ h))
      _ = degreeBudget (k + 1) := by
        rw [add_comm]
        exact (Finset.sum_range_succ (fun i => weight (i + 1)) k).symm

/-- Each vertex with a strict degree drop pays at least the last summand of its old budget. -/
private theorem energy_drop_on {G H : SimpleGraph V} (hle : H ≤ G) (s : Finset V)
    (hdeg : ∀ w ∈ s, H.degree w < G.degree w) :
    (∑ w ∈ s, weight (G.degree w)) + energy H ≤ energy G := by
  have pointwise (w : V) :
      (if w ∈ s then weight (G.degree w) else 0) + degreeBudget (H.degree w)
        ≤ degreeBudget (G.degree w) := by
    by_cases hw : w ∈ s
    · rw [if_pos hw]
      exact weight_add_degreeBudget_le (hdeg w hw)
    · rw [if_neg hw, zero_add]
      exact degreeBudget_mono (degree_le_of_le hle)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, degreeBudget,
    energy] using
    (Finset.sum_le_sum (s := Finset.univ) (fun w _ => pointwise w))

theorem energy_drop {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    mass p + energy (G \ p.toSubgraph.spanningCoe) ≤ energy G := by
  apply energy_drop_on sdiff_le p.support.toFinset
  intro w hw
  rw [degree, degree, neighborFinset_sdiff]
  apply Finset.card_lt_card
  apply Finset.sdiff_ssubset
  · exact Set.toFinset_subset_toFinset.mpr (p.toSubgraph.neighborSet_subset w)
  · apply Finset.card_pos.mp
    rw [card_neighborFinset_eq_degree, Subgraph.degree_spanningCoe, Subgraph.degree,
      Set.fintypeCard_eq_ncard, hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hw)]
    decide

end Research184
