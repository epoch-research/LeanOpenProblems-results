import FormalConjecturesUtil

/-!
# A bounded degree budget for cycle deletion

At degree `d` the potential is the sum of the first `d` terms of the real p-series
with exponent `1 + α`. In particular its final increment at *positive* degree `d`
is exactly `d ^ (-1 - α)`. A loss of degree pays this increment, while the total
amount initially available is at most `cap α` per vertex when `0 < α`.

`cycle_drop_rpow` uses the unshifted degree weight; `cycle_drop` uses `weight`, whose
argument is shifted by one. In both cases one sums only over the support finset.
`linear_bound_of_heavy_or_peel` combines the budget with an abstract gluing/peeling
hypothesis; it does not assume that such a local reduction exists unconditionally.
-/

namespace Erdos184.WeightedBudget

open SimpleGraph
open scoped Classical

/-- Shift the degree by one to give a positive, finite weight even at zero. -/
noncomputable def weight (α : ℝ) (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ (-1 - α)

theorem weight_pos (α : ℝ) (d : ℕ) : 0 < weight α d :=
  Real.rpow_pos_of_pos (by positivity) _

theorem weight_nonneg (α : ℝ) (d : ℕ) : 0 ≤ weight α d := (weight_pos α d).le

theorem weight_antitone {α : ℝ} (hα : 0 < α) : Antitone (weight α) := by
  intro m n h
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    (by linarith)

theorem summable_weight {α : ℝ} (hα : 0 < α) : Summable (weight α) := by
  have hs : Summable (fun j : ℕ ↦ (j : ℝ) ^ (-1 - α)) := Real.summable_nat_rpow.mpr (by linarith)
  apply ((summable_nat_add_iff 1).mpr hs).congr
  intro j
  simp [weight]

/-- The truncated p-series. At degree zero the potential is zero. -/
noncomputable def potential (α : ℝ) (d : ℕ) : ℝ := ∑ j ∈ Finset.range d, weight α j

/-- A degree-independent bound for the potential, for positive `α`. -/
noncomputable def cap (α : ℝ) : ℝ := ∑' j, weight α j

@[simp] theorem potential_zero (α : ℝ) : potential α 0 = 0 := by simp [potential]

theorem potential_succ (α : ℝ) (d : ℕ) :
    potential α (d + 1) = potential α d + weight α d := Finset.sum_range_succ ..

theorem potential_nonneg (α : ℝ) (d : ℕ) : 0 ≤ potential α d :=
  Finset.sum_nonneg fun j _ ↦ weight_nonneg α j

theorem potential_mono (α : ℝ) : Monotone (potential α) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ ↦ weight_nonneg α j

theorem cap_nonneg (α : ℝ) : 0 ≤ cap α := tsum_nonneg (weight_nonneg α)

theorem potential_le_cap {α : ℝ} (hα : 0 < α) (d : ℕ) : potential α d ≤ cap α :=
  (summable_weight hα).sum_le_tsum _ fun j _ ↦ weight_nonneg α j

theorem one_le_cap {α : ℝ} (hα : 0 < α) : 1 ≤ cap α := by
  simpa [potential, weight] using potential_le_cap hα 1

/-- A strict decrease in degree pays at least the final increment, without any assumption on `α`. -/
theorem rpow_le_potential_drop (α : ℝ) {e d : ℕ} (h : e < d) :
    (d : ℝ) ^ (-1 - α) ≤ potential α d - potential α e := by
  cases d with
  | zero => omega
  | succ n =>
    have hle := potential_mono α (Nat.le_of_lt_succ h)
    rw [Nat.cast_succ, potential_succ]
    change weight α n ≤ potential α n + weight α n - potential α e
    linarith

theorem weight_le_potential_drop {α : ℝ} (hα : 0 < α) {e d : ℕ} (h : e < d) :
    weight α d ≤ potential α d - potential α e := by
  have hw := weight_antitone hα h.le
  have hm := potential_mono α (Nat.succ_le_of_lt h)
  rw [potential_succ] at hm
  linarith

variable {V : Type*} [Fintype V]

/-- Sum the vertex potential on the entire vertex type, including isolated vertices. -/
noncomputable def budget (α : ℝ) (G : SimpleGraph V) : ℝ := ∑ u, potential α (G.degree u)

/-- Read the budget using any supplied instances for the neighbor sets. -/
theorem budget_eq_sum (α : ℝ) (G : SimpleGraph V) [G.LocallyFinite] :
    budget α G = ∑ u, potential α (G.degree u) := by
  simp only [budget, ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

theorem budget_nonneg (α : ℝ) (G : SimpleGraph V) : 0 ≤ budget α G :=
  Finset.sum_nonneg fun _ _ ↦ potential_nonneg _ _

@[simp] theorem budget_bot (α : ℝ) : budget α (⊥ : SimpleGraph V) = 0 := by
  simp [budget, degree]

theorem budget_mono (α : ℝ) {H G : SimpleGraph V} (h : H ≤ G) : budget α H ≤ budget α G :=
  Finset.sum_le_sum fun _ _ ↦ potential_mono α (degree_le_of_le h)

theorem budget_le {α : ℝ} (hα : 0 < α) (G : SimpleGraph V) :
    budget α G ≤ cap α * Fintype.card V := by
  calc
    budget α G ≤ ∑ _ : V, cap α := Finset.sum_le_sum fun _ _ ↦ potential_le_cap hα _
    _ = _ := by simp [mul_comm]

/-- Inducing on a smaller carrier cannot increase the budget. The enumeration of
that carrier may be chosen independently. -/
theorem budget_induce_le (α : ℝ) (G : SimpleGraph V) (S : Set V) [Fintype S] :
    budget α (G.induce S) ≤ budget α G := by
  have hdeg (u : S) : (G.induce S).degree u ≤ G.degree u.val := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective
      (fun x : (G.induce S).neighborSet u ↦ (⟨x.val.val, x.property⟩ : G.neighborSet u.val))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet u.val ↦ z.val) h)))
  calc
    budget α (G.induce S) ≤ ∑ u : S, potential α (G.degree u.val) :=
      Finset.sum_le_sum fun u _ ↦ potential_mono α (hdeg u)
    _ = ∑ u ∈ S.toFinset, potential α (G.degree u) :=
      (Finset.sum_subtype (p := fun x ↦ x ∈ S) S.toFinset (fun _ ↦ Set.mem_toFinset)
        (fun x ↦ potential α (G.degree x))).symm
    _ ≤ budget α G := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ potential_nonneg _ _

/-- The cycle score uses degrees in the **current ambient graph**, not in the cycle graph.
The repeated endpoint of the closed walk is counted only once. -/
noncomputable def cycleWeight (α : ℝ) {G : SimpleGraph V} {v : V} (p : G.Walk v v) : ℝ :=
  ∑ u ∈ p.support.toFinset, weight α (G.degree u)

/-- Read the score with the caller's decidable equality and degree instances. -/
theorem cycleWeight_eq_sum (α : ℝ) {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    [DecidableEq V] [G.LocallyFinite] :
    cycleWeight α p = ∑ u ∈ p.support.toFinset, weight α (G.degree u) := by
  unfold cycleWeight
  apply Finset.sum_congr
  · ext; simp
  · intro u _
    simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

omit [Fintype V] in
private theorem degree_sdiff_add {H G : SimpleGraph V} (h : H ≤ G) (u : V)
    [Fintype ((G \ H).neighborSet u)] [Fintype (H.neighborSet u)] [Fintype (G.neighborSet u)] :
    (G \ H).degree u + H.degree u = G.degree u := by
  simp only [degree, neighborFinset_sdiff]
  exact Finset.card_sdiff_add_card_eq_card fun x hx ↦
    (G.mem_neighborFinset u x).mpr (h ((H.mem_neighborFinset u x).mp hx))

/-- Each vertex of the cycle loses exactly two incident edges. -/
theorem degree_delete_cycle_add_two {G : SimpleGraph V} {v u : V} (p : G.Walk v v)
    [Fintype ((G \ p.toSubgraph.spanningCoe).neighborSet u)] [Fintype (G.neighborSet u)]
    (hp : p.IsCycle) (hu : u ∈ p.support) :
    (G \ p.toSubgraph.spanningCoe).degree u + 2 = G.degree u := by
  have htwo : p.toSubgraph.spanningCoe.degree u = 2 := by
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    exact hp.ncard_neighborSet_toSubgraph_eq_two hu
  simpa only [htwo] using degree_sdiff_add p.toSubgraph.spanningCoe_le u

private theorem cycle_drop_aux (α : ℝ) {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    [DecidableEq V] [G.LocallyFinite] (hp : p.IsCycle) (w : ℕ → ℝ)
    (hw : ∀ {e d : ℕ}, e < d → w d ≤ potential α d - potential α e) :
    ∑ u ∈ p.support.toFinset, w (G.degree u) ≤ budget α G - budget α (G \ p.toSubgraph.spanningCoe) := by
  let H := G \ p.toSubgraph.spanningCoe
  let D (u : V) := potential α (G.degree u) - potential α (H.degree u)
  calc
    _ ≤ ∑ u ∈ p.support.toFinset, D u := by
      apply Finset.sum_le_sum
      intro u hu
      apply hw
      have htwo := degree_delete_cycle_add_two p hp (List.mem_toFinset.mp hu)
      change (G \ p.toSubgraph.spanningCoe).degree u < G.degree u
      omega
    _ ≤ ∑ u, D u := Finset.sum_le_univ_sum_of_nonneg fun u ↦
      sub_nonneg.mpr (potential_mono α (degree_le_of_le (show H ≤ G from sdiff_le)))
    _ = budget α G - budget α H := by
      simp only [D, Finset.sum_sub_distrib, budget, ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

/-- The original, unshifted weight; the coefficient in the drop estimate is one. -/
theorem cycle_drop_rpow (α : ℝ) {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    [DecidableEq V] [G.LocallyFinite] (hp : p.IsCycle) :
    ∑ u ∈ p.support.toFinset, (G.degree u : ℝ) ^ (-1 - α) ≤
      budget α G - budget α (G \ p.toSubgraph.spanningCoe) :=
  cycle_drop_aux α p hp _ fun h ↦ rpow_le_potential_drop α h

/-- Shifted weights also lower-bound the drop, with the same coefficient. -/
theorem cycle_drop {α : ℝ} (hα : 0 < α) {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsCycle) :
    cycleWeight α p ≤ budget α G - budget α (G \ p.toSubgraph.spanningCoe) :=
  cycle_drop_aux α p hp _ fun h ↦ weight_le_potential_drop hα h

theorem heavy_cycle_drop {α : ℝ} (hα : 0 < α) {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsCycle) (hw : 1 ≤ cycleWeight α p) :
    1 ≤ budget α G - budget α (G \ p.toSubgraph.spanningCoe) := hw.trans (cycle_drop hα p hp)

section Induction

universe u

/-- The numerical cost of a graph. The vertex type can change after a peel. -/
abbrev GraphCost := {U : Type u} → [Fintype U] → SimpleGraph U → ℝ

/-- Retire the nonempty set `S`. One may delete additional donor edges: the
recursive graph is induced in `H ≤ G`, not necessarily in `G` itself. -/
def CheapPeel (P : GraphCost.{u}) (C : ℝ) {U : Type u} [Fintype U] (G : SimpleGraph U) : Prop :=
  ∃ (S : Finset U) (H : SimpleGraph U), S.Nonempty ∧ H ≤ G ∧
    P G ≤ C * S.card + P (H.induce ((S : Set U)ᶜ))

/-- Alternatives for the amortized induction: a terminal bound, one step paid
by a unit of budget, or a peel paid for by the retired vertices. -/
def PaidOrPeel (P : GraphCost.{u}) (α C : ℝ) {U : Type u} [Fintype U] (G : SimpleGraph U) : Prop :=
  P G ≤ C * Fintype.card U ∨
    (∃ H : SimpleGraph U, 1 ≤ budget α G - budget α H ∧ P G ≤ 1 + P H) ∨ CheapPeel P C G

/-- For an unshifted heavy cycle, discharge the paid branch directly. -/
theorem PaidOrPeel.of_cycle_rpow {P : GraphCost.{u}} {α C : ℝ} {U : Type u} [Fintype U]
    {G : SimpleGraph U} {v : U} (p : G.Walk v v) [DecidableEq U] [G.LocallyFinite]
    (hp : p.IsCycle) (hw : 1 ≤ ∑ x ∈ p.support.toFinset, (G.degree x : ℝ) ^ (-1 - α))
    (hglue : P G ≤ 1 + P (G \ p.toSubgraph.spanningCoe)) : PaidOrPeel P α C G :=
  Or.inr (Or.inl ⟨_, hw.trans (cycle_drop_rpow α p hp), hglue⟩)

/-- Graph-specific alternative with a heavy closed simple cycle and its gluing inequality. -/
def HeavyOrPeel (P : GraphCost.{u}) (α C : ℝ) {U : Type u} [Fintype U] (G : SimpleGraph U) : Prop :=
  P G ≤ C * Fintype.card U ∨
    (∃ (v : U) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ cycleWeight α p ∧
      P G ≤ 1 + P (G \ p.toSubgraph.spanningCoe)) ∨ CheapPeel P C G

/-- A unit of budget pays for the cycle, leaving only cheap peels to be charged to vertices. -/
theorem HeavyOrPeel.paidOrPeel {P : GraphCost.{u}} {α C : ℝ} (hα : 0 < α)
    {U : Type u} [Fintype U] {G : SimpleGraph U} (h : HeavyOrPeel P α C G) : PaidOrPeel P α C G := by
  rcases h with h | ⟨v, p, hp, hw, hcost⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨_, heavy_cycle_drop hα p hp hw, hcost⟩)
  · exact Or.inr (Or.inr h)

/-- The amortized invariant before bounding the budget by a constant times the order.
The natural-number rank `card U + ⌊budget α G⌋₊` decreases in **both** recursive cases. -/
theorem amortized_bound_of_paid_or_peel {α C : ℝ} (P : GraphCost.{u})
    (step : ∀ {U : Type u} [Fintype U] (G : SimpleGraph U), PaidOrPeel P α C G)
    {U : Type u} [Fintype U] (G : SimpleGraph U) :
    P G ≤ C * Fintype.card U + budget α G := by
  let rank {W : Type u} [Fintype W] (F : SimpleGraph W) := Fintype.card W + ⌊budget α F⌋₊
  suffices aux : ∀ (n : ℕ) {W : Type u} [Fintype W] (F : SimpleGraph W), rank F = n →
      P F ≤ C * Fintype.card W + budget α F from aux _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ F hn
    rcases step F with h | ⟨H, hd, hg⟩ | ⟨S, H, hS, hH, hg⟩
    · exact h.trans (le_add_of_nonneg_right (budget_nonneg α F))
    · have hf := Nat.floor_mono (show budget α H + 1 ≤ budget α F by linarith)
      rw [Nat.floor_add_one (budget_nonneg α H)] at hf
      have hrec := ih (rank H) (by dsimp only [rank] at hn ⊢; omega) H rfl
      linarith
    · let R := H.induce ((S : Set W)ᶜ)
      have hbud : budget α R ≤ budget α F :=
        (budget_induce_le α H ((S : Set W)ᶜ)).trans (budget_mono α hH)
      have hcard : Fintype.card (↥((S : Set W)ᶜ)) + S.card = Fintype.card W := by
        rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
        exact Nat.sub_add_cancel S.card_le_univ
      have hrec := ih (rank R) (by
        have := Finset.card_pos.mpr hS
        have := Nat.floor_mono hbud
        dsimp only [rank] at hn ⊢
        omega) R rfl
      have hc : (Fintype.card (↥((S : Set W)ᶜ)) : ℝ) + S.card = Fintype.card W := by
        exact_mod_cast hcard
      calc
        P F ≤ C * S.card + P R := hg
        _ ≤ C * S.card + (C * Fintype.card (↥((S : Set W)ᶜ)) + budget α R) := by linarith
        _ = C * Fintype.card W + budget α R := by rw [← hc]; ring
        _ ≤ _ := by linarith

/-- Per-graph uniform linear conclusion. This version accepts any paid deletion,
including a cycle certified using `cycle_drop_rpow` rather than shifted weights. -/
theorem linear_bound_of_paid_or_peel {α C : ℝ} (hα : 0 < α) (P : GraphCost.{u})
    (step : ∀ {U : Type u} [Fintype U] (G : SimpleGraph U), PaidOrPeel P α C G)
    {U : Type u} [Fintype U] (G : SimpleGraph U) :
    P G ≤ (C + cap α) * Fintype.card U := by
  rw [add_mul]
  exact (amortized_bound_of_paid_or_peel P step G).trans (by linarith [budget_le hα G])

/-- If every graph is terminal, has a gluable heavy cycle, or admits a cheap nonempty
peel, then the same constant `C + cap α` works regardless of its vertex type or order. -/
theorem linear_bound_of_heavy_or_peel {α C : ℝ} (hα : 0 < α) (P : GraphCost.{u})
    (step : ∀ {U : Type u} [Fintype U] (G : SimpleGraph U), HeavyOrPeel P α C G)
    {U : Type u} [Fintype U] (G : SimpleGraph U) :
    P G ≤ (C + cap α) * Fintype.card U :=
  linear_bound_of_paid_or_peel hα P (fun F ↦ (step F).paidOrPeel hα) G

end Induction

end Erdos184.WeightedBudget
