import Submission.CostWeight

/-! # A bounded degree potential for deleting heavy cycles -/

open SimpleGraph
open scoped Classical

namespace EG

/-- The potential at one vertex, with the degree `d` weight as its last increment. -/
noncomputable def dpot (a : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, wt a (j + 1)

/-- Sum of the vertex potentials in a finite graph. -/
noncomputable def pot {V : Type*} [Fintype V] (a : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ v, dpot a (G.degree v)

theorem wt_bounds (a : ℝ) (d : ℕ) : 0 ≤ wt a d ∧ wt a d ≤ 1 := by
  unfold wt
  exact ⟨by positivity, min_le_left _ _⟩

@[simp] theorem dpot_zero (a : ℝ) : dpot a 0 = 0 := by simp [dpot]

theorem dpot_succ (a : ℝ) (d : ℕ) : dpot a (d + 1) = dpot a d + wt a (d + 1) :=
  Finset.sum_range_succ _ _

theorem dpot_nonneg (a : ℝ) (d : ℕ) : 0 ≤ dpot a d :=
  Finset.sum_nonneg fun _ _ => (wt_bounds _ _).1

theorem dpot_mono (a : ℝ) : Monotone (dpot a) := by
  refine monotone_nat_of_le_succ fun d => ?_
  rw [dpot_succ]
  exact le_add_of_nonneg_right (wt_bounds _ _).1

/-- Any strict degree drop pays for at least the last increment at the old degree. -/
theorem dpot_add_wt_le_of_lt (a : ℝ) {e d : ℕ} (h : e < d) :
    dpot a e + wt a d ≤ dpot a d := by
  cases d with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ d =>
    rw [dpot_succ]
    exact add_le_add_left (dpot_mono a (Nat.le_of_lt_succ h)) _

/-- The degree potential is uniformly bounded by `2048` times a convergent p-series. -/
theorem exists_dpot_bound_of_lt_one (a : ℝ) (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d, dpot a d ≤ C := by
  let g (j : ℕ) : ℝ := 2048 / ((j + 1 : ℕ) : ℝ) ^ (2 - a)
  have hs := Real.summable_nat_rpow_inv.mpr (show 1 < 2 - a by linarith only [ha1])
  have hsum : Summable g := by
    simpa only [g, div_eq_mul_inv] using ((summable_nat_add_iff 1).mpr hs).mul_left (2048 : ℝ)
  have hg (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  refine ⟨∑' j, g j, tsum_nonneg hg, fun d => ?_⟩
  calc
    dpot a d ≤ ∑ j ∈ Finset.range d, g j := by
      apply Finset.sum_le_sum
      intro j _
      rw [wt, max_eq_right (by omega : 1 ≤ j + 1)]
      exact min_le_right _ _
    _ ≤ ∑' j, g j := hsum.sum_le_tsum _ fun j _ => hg j

set_option linter.unusedVariables false in
/-- Parameter-range interface; only the upper bound `a < 1` is needed for summability. -/
theorem exists_pot_bound (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d, dpot a d ≤ C := exists_dpot_bound_of_lt_one a ha1

variable {V W : Type*} [Fintype V] [Fintype W] {G H : SimpleGraph V}

theorem pot_nonneg (a : ℝ) (G : SimpleGraph V) : 0 ≤ pot a G :=
  Finset.sum_nonneg fun _ _ => dpot_nonneg _ _

theorem pot_le_card_mul (a C : ℝ) (hC : ∀ d, dpot a d ≤ C) (G : SimpleGraph V) :
    pot a G ≤ (Fintype.card V : ℝ) * C := calc
  pot a G ≤ ∑ _ : V, C := Finset.sum_le_sum fun v _ => hC (G.degree v)
  _ = _ := by simp

/-- Monotonicity under injective graph homomorphisms, not just induced embeddings. -/
theorem pot_mono_of_copy (a : ℝ) {J : SimpleGraph W} (c : Copy G J) : pot a G ≤ pot a J := calc
  pot a G ≤ ∑ v, dpot a (J.degree (c v)) :=
    Finset.sum_le_sum fun v _ => dpot_mono a (c.degree_le v)
  _ = ∑ w ∈ Finset.univ.image c, dpot a (J.degree w) := by
    symm
    apply Finset.sum_image
    exact c.injective.injOn
  _ ≤ pot a J := Finset.sum_le_univ_sum_of_nonneg fun w => dpot_nonneg a (J.degree w)

theorem pot_mono_of_incl (a : ℝ) (h : H ≤ G) : pot a H ≤ pot a G :=
  pot_mono_of_copy a (Copy.ofLE H G h)

theorem pot_induce_le (a : ℝ) (G : SimpleGraph V) (s : Finset V) :
    pot a (G.induce (s : Set V)) ≤ pot a G := pot_mono_of_copy a (Copy.induce G s)

/-- Distinct vertices whose degrees drop can all be charged in the same deletion. -/
theorem pot_add_weight_le_of_degree_drop (a : ℝ) (h : H ≤ G) (s : Finset V)
    (hs : ∀ x ∈ s, H.degree x < G.degree x) :
    pot a H + ∑ x ∈ s, wt a (G.degree x) ≤ pot a G := by
  unfold pot
  rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
  calc
    ∑ x ∈ s, wt a (G.degree x) ≤ ∑ x ∈ s, (dpot a (G.degree x) - dpot a (H.degree x)) :=
      Finset.sum_le_sum fun x hx => le_sub_iff_add_le'.mpr (dpot_add_wt_le_of_lt a (hs x hx))
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x =>
      sub_nonneg.mpr (dpot_mono a (degree_le_of_le (v := x) h))

variable {v : V}

omit [Fintype V] in
/-- A cycle contains at least its first edge. -/
theorem cycle_spanningCoe_ne_bot (p : G.Walk v v) (hc : p.IsCycle) :
    p.toSubgraph.spanningCoe ≠ ⊥ :=
  ne_bot_iff_exists_adj.mpr ⟨v, p.snd, p.toSubgraph_adj_snd hc.not_nil⟩

omit [Fintype V] in
theorem cycle_sdiff_lt (p : G.Walk v v) (hc : p.IsCycle) : G \ p.toSubgraph.spanningCoe < G :=
  sdiff_lt p.toSubgraph.spanningCoe_le (cycle_spanningCoe_ne_bot p hc)

theorem cycle_sdiff_card_lt (p : G.Walk v v) (hc : p.IsCycle) :
    (G \ p.toSubgraph.spanningCoe).edgeFinset.card < G.edgeFinset.card :=
  Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr (cycle_sdiff_lt p hc))

/-- Removing a cycle strictly decreases the degree at every vertex of its support. -/
theorem degree_sdiff_cycle_lt (p : G.Walk v v) (hc : p.IsCycle) {x : V} (hx : x ∈ p.support) :
    (G \ p.toSubgraph.spanningCoe).degree x < G.degree x := by
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := p.toSubgraph.neighborSet x)
    (by rw [hc.ncard_neighborSet_toSubgraph_eq_two hx]; decide)
  simp only [← card_neighborSet_eq_degree]
  apply Set.card_lt_card
  apply (Set.ssubset_iff_of_subset (neighborSet_mono sdiff_le x)).mpr
  exact ⟨y, p.toSubgraph.adj_sub hy, fun h => h.2 hy⟩

/-- The potential drop dominates the entire support weight, without counting the basepoint twice. -/
theorem pot_sdiff_cycle_add_le (a : ℝ) (p : G.Walk v v) (hc : p.IsCycle) :
    pot a (G \ p.toSubgraph.spanningCoe) + ∑ x ∈ p.support.toFinset, wt a (G.degree x) ≤
      pot a G :=
  pot_add_weight_le_of_degree_drop a sdiff_le _ fun _ hx => by
    convert! degree_sdiff_cycle_lt p hc (List.mem_toFinset.mp hx)

/-- The subgraph of a heavy cycle is a nonempty deletable piece of cost one. -/
theorem heavy_delete (a : ℝ) (p : G.Walk v v) (hc : p.IsCycle)
    (heav : (1 : ℝ) ≤ ∑ x ∈ p.support.toFinset, wt a (G.degree x)) :
    p.toSubgraph.spanningCoe ≤ G ∧ p.toSubgraph.spanningCoe ≠ ⊥ ∧
      pot a (G \ p.toSubgraph.spanningCoe) + 1 ≤ pot a G :=
  ⟨p.toSubgraph.spanningCoe_le, cycle_spanningCoe_ne_bot p hc,
    (add_le_add_right heav _).trans (pot_sdiff_cycle_add_le a p hc)⟩

end EG
